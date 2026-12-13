import SeriesFraction
import Dimension

/-! # Clearing a common denominator gives an Euler differential equation -/
noncomputable section
namespace LongJump
open PowerSeries
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option linter.unusedSimpArgs false

theorem split_product {u H P : PS} (he : R u * H=P)
    (r i : ℕ) (hi : i ≤ r) :
    R u ^ i * H^r = H^(r-i) * P^i := by
  rw [← he,mul_pow]
  calc
    _ = R u^i * (H^(r-i) * H^i) := by rw [← pow_add,Nat.sub_add_cancel hi]
    _ = _ := by ring

theorem clear_products {u H P M : PS} {f A : ℕ → PS}
    (he : R u * H=P) {d : ℕ} (hm : ∀ k < d, f k * M = A k)
    (r : ℕ) (a : Fin (r+1) → Fin d → ℂ) (b : Fin (r+1) → ℂ) :
    ((∑ i, ∑ k, C (a i k)*(R u^(r-i.val) * f k.val)) +
      (∑ i, C (b i)*R u^i.val)) * (H^r*M) =
    (∑ i, ∑ k, C (a i k)*(H^i.val*P^(r-i.val)*A k.val)) +
    (∑ i, C (b i)*(H^(r-i.val)*P^i.val*M)) := by
  rw [add_mul]
  simp only [Finset.sum_mul]
  refine congrArg₂ (fun x y : PS => x+y) ?_ ?_
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    have hr := split_product he r (r-i.val) (by omega)
    rw [Nat.sub_sub_self (by omega : i.val ≤ r)] at hr
    rw [← hm k k.isLt,← hr]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [← split_product he r i.val (by omega)]
    ring

theorem existence_ode {D P H : Polynomial ℂ} {d : ℕ}
    (hp : P.natDegree ≤ d) (hh : H.natDegree ≤ d)
    (hp0 : P.eval 0=0) (hp1 : (Polynomial.derivative P).eval 0 = 1)
    (hh0 : H.eval 0=1) (hd0 : D.eval 0=1)
    (hr : Polynomial.X*D*H=P*(Polynomial.X+1)) :
    ∃ (r : ℕ) (a : Fin (r+1) → Fin d → ℂ) (b : Fin (r+1) → ℂ),
      (∃ i k, a i k ≠ 0) ∧
      (∑ i, ∑ k, C (a i k)*(R (weightU D) ^ (r-i.val) *
        (theta (weightU D))^[k.val] (weightF D))) +
      (∑ i, C (b i) * R (weightU D)^i.val) = 0 := by
  obtain ⟨M,A,hM,hA⟩ := Fraction.common (Fraction.iter hd0) d
  obtain ⟨r,a,b,ha,he⟩ := dim_rel hp hh hp0 hp1 hh0 hM A
  refine ⟨r,a,b,ha,?_⟩
  have hn : (H:PS)^r*(M:PS) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    simp only [map_mul,map_pow,Cert.ps_const hh0,Cert.ps_const hM,one_pow,
      mul_one,map_zero,one_ne_zero] at hc
  apply mul_right_cancel₀ hn
  rw [zero_mul]
  have h := congrArg (Polynomial.coeToPowerSeries.ringHom :
    Polynomial ℂ →+* PS) he
  simp only [map_sum,map_add,map_mul,map_pow,map_zero] at h
  simp only [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C] at h
  rw [clear_products (Cert.identityR hd0 hr) hA r a b]
  exact h

#print axioms existence_ode
end LongJump

