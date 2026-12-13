import GeneralMinima
import Optimal

/-!
# The point (m,q) = (2,1) is exactly the original Pascal sum
No generating-function equality is assumed in passing from the two
independent formalizations to the common Pareto statement.
-/
noncomputable section
namespace LongJump
open PowerSeries
open A137644Minimal
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option linter.unusedSimpArgs false

abbrev Cbin (n k : ℕ) : ℂ := A137644.choose n k

lemma cbin_add (n k : ℕ) : Cbin (n+1) (k+1) = Cbin n k + Cbin n (k+1) := by
  unfold Cbin
  rw [A137644.choose,Int.cast_add]

lemma ps_pascal (n k : ℕ) : coeff k ((1+X:PS)^n) = Cbin n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [Cbin,A137644.choose,coeff_one]
  | succ n ih =>
    cases k with
    | zero => simp [Cbin,A137644.choose,coeff_zero_eq_constantCoeff_apply]
    | succ k =>
      rw [pow_succ,mul_add,mul_one,map_add,coeff_succ_mul_X,ih,ih,cbin_add,add_comm]

lemma negpow (N l : ℕ) (F H : PS) :
    coeff l (F*((1-X*H)⁻¹)^(N+1)) =
      ∑ i ∈ Finset.range (l+1), Cbin (N+i) i * coeff (l-i) (F*H^i) := by
  induction l generalizing N F with
  | zero =>
    simp [Cbin,A137644.choose_zero,coeff_zero_eq_constantCoeff_apply,constantCoeff_inv]
  | succ l ih =>
    let V : PS := (1-X*H)⁻¹
    have hh : V*(1-X*H)=1 := PowerSeries.inv_mul_cancel _ (by simp)
    have aux (n : ℕ) : coeff (l+1) (F*V^(n+1)) =
        coeff (l+1) (F*V^n) + coeff l (F*H*V^(n+1)) := by
      have h : F*V^(n+1)=F*V^n+X*(F*H*V^(n+1)) := by
        rw [pow_succ]
        linear_combination F*V^n*hh
      rw [h,map_add,coeff_succ_X_mul]
    have hf (i : ℕ) : F*H*H^i = F*H^(i+1) := by rw [pow_succ'];ring
    induction N with
    | zero =>
      rw [aux 0,pow_zero,mul_one,ih 0 (F*H),Finset.sum_range_succ' _ (l+1)]
      simp only [hf,zero_add,Cbin,A137644.choose_self,Nat.succ_sub_succ_eq_sub,
        Int.cast_one,one_mul,pow_zero,mul_one,Nat.sub_zero]
      rw [add_comm]
    | succ N ni =>
      rw [aux (N+1),ih (N+1) (F*H),ni,Finset.sum_range_succ' _ (l+1),
        Finset.sum_range_succ' (fun i => Cbin (N+1+i) i * coeff (l+1-i) (F*H^i)) (l+1)]
      rw [add_right_comm,← Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        rw [hf,show N+1+i = N+(i+1) by omega,
          show N+1+(i+1) = N+(i+1)+1 by omega,cbin_add,Nat.succ_sub_succ_eq_sub]
        ring
      · simp [Cbin,A137644.choose_zero]

lemma total_as_sum (f : ℕ → ℤ) (n : ℕ) :
    (A137644.total f n:ℂ) = ∑ k ∈ Finset.range n, (f k:ℂ) := by
  induction n with
  | zero => simp [A137644.total]
  | succ n ih => rw [A137644.total,Int.cast_add,ih,Finset.sum_range_succ]

theorem at_pascal : weighted (D 2 1)=aC := by
  funext n
  have hd : (D 2 1:PS) = 1-X*(1+X) := by
    simp [D,Polynomial.coe_sub,Polynomial.coe_X,Polynomial.coe_one]
    <;> ring
  rw [weighted,hd,negpow,aC,A137644.a,total_as_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_add,ps_pascal,Int.cast_mul]

theorem weighted_pareto (r h : ℕ) :
    (∃ r' h', r' ≤ r ∧ h' ≤ h ∧ HasRelation (weighted (D 2 1)) r' h') ↔
      (3 ≤ r ∧ 3 ≤ h) ∨ (4 ≤ r ∧ 2 ≤ h) := by
  rw [at_pascal]
  exact A137644Minimal.pareto r h

#print axioms at_pascal
#print axioms weighted_pareto
end LongJump
