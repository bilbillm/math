import SeriesBridge

/-!
# Eventual relations are equivalent to polynomial inhomogeneous Euler relations
The equivalence includes the finite initial exception set and every complex
polynomial coefficient, with no bound on its degree.
-/
noncomputable section
namespace LongJump
open PowerSeries
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

def IsPoly (u F : PS) : Prop :=
  ∃ (M : ℕ) (b : ℕ → ℂ), F = ∑ i ∈ Finset.range M, C (b i) * (R u)^i

theorem poly_iff {u : PS} (hu : constantCoeff u=1) (F : PS) :
    IsPoly u F ↔ ∃ M : ℕ, ∀ n : ℕ, M ≤ n → trf u F n=0 := by
  constructor
  · rintro ⟨M,b,rfl⟩
    refine ⟨M,?_⟩
    intro n hn
    rw [trf_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have h : i ≠ n := by have := Finset.mem_range.mp hi;omega
    rw [trf_C_mul,trf_R_delta hu,ite_eq_right h,mul_zero]
  · rintro ⟨M,h⟩
    refine ⟨M,trf u F,trf_injective hu ?_⟩
    funext n
    simp only [trf_sum,trf_C_mul,trf_R_delta hu,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_range]
    split
    · rfl
    · exact h n (by omega)

def actor (u : PS) (p : Polynomial ℂ) (F : PS) : PS :=
  ∑ k ∈ p.support, C (p.coeff k) * (theta u)^[k] F

theorem trf_actor {u : PS} (hu : constantCoeff u = 1)
    (p : Polynomial ℂ) (F : PS) (n : ℕ) :
    trf u (actor u p F) n = p.eval (n:ℂ)*trf u F n := by
  simp only [actor,trf_sum,trf_C_mul,trf_theta_iter hu,Polynomial.eval_eq_sum,
    Polynomial.sum_def,Finset.sum_mul,mul_assoc]

/-- A polynomial family p indexed by forward shifts. -/
def ode (u : PS) (r : ℕ) (p : ℕ → Polynomial ℂ) (F : PS) : PS :=
  ∑ j ∈ Finset.range (r+1),
    actor u ((p j).comp (Polynomial.X-Polynomial.C (r:ℂ))) ((R u)^(r-j)*F)

theorem trf_ode {u : PS} (hu : constantCoeff u=1)
    (r : ℕ) (p : ℕ → Polynomial ℂ) (F : PS) (n : ℕ) :
    trf u (ode u r p F) (n+r) =
    ∑ j ∈ Finset.range (r+1), (p j).eval (n:ℂ) * trf u F (n+j) := by
  unfold ode
  rw [trf_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [trf_actor hu,Polynomial.eval_comp,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C,Nat.cast_add,add_sub_cancel_right]
  rw [show n+r=n+j+(r-j) by omega,trf_R_pow hu]

def Eventual (a : ℕ → ℂ) (r : ℕ) (p : ℕ → Polynomial ℂ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∑ j ∈ Finset.range (r+1), (p j).eval (n:ℂ)*a (n+j) = 0

theorem eventual_iff {u : PS} (hu : constantCoeff u=1)
    (r : ℕ) (p : ℕ → Polynomial ℂ) (F : PS) :
    Eventual (trf u F) r p ↔ IsPoly u (ode u r p F) := by
  rw [poly_iff hu]
  constructor
  · rintro ⟨N,h⟩
    refine ⟨N+r,?_⟩
    intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+r := ⟨n-r,by omega⟩
    rw [trf_ode hu,h k (by omega)]
  · rintro ⟨N,h⟩
    refine ⟨N,?_⟩
    intro n hn
    rw [← trf_ode hu,h _ (by omega)]

/-- The power series in the diagonal extraction, with D a polynomial and D(0)=1. -/
def weightU (D : Polynomial ℂ) : PS := (1+X)*(D : PS)⁻¹
def weightF (D : Polynomial ℂ) : PS := (D:PS)⁻¹*(delta (weightU D))⁻¹
def weighted (D : Polynomial ℂ) (n : ℕ) : ℂ :=
  coeff n ((1+X)^n * ((D : PS)⁻¹)^(n+1))

theorem weightU0 {D : Polynomial ℂ} (h : D.eval 0 = 1) :
    constantCoeff (weightU D) = 1 := by
  simp [weightU,Polynomial.constantCoeff_coe,Polynomial.coeff_zero_eq_eval_zero,h]

theorem trf_weighted (D : Polynomial ℂ) : trf (weightU D) (weightF D) = weighted D := by
  funext n
  have h := PowerSeries.inv_mul_cancel (delta (weightU D)) (by rw [delta0];norm_num)
  rw [weighted,trf,weightF,mul_assoc,← mul_assoc (delta (weightU D))⁻¹,h,one_mul,
    weightU,mul_pow,pow_succ]
  ring_nf

theorem weighted_iff {D : Polynomial ℂ} (h : D.eval 0 = 1)
    (r : ℕ) (p : ℕ → Polynomial ℂ) :
    Eventual (weighted D) r p ↔ IsPoly (weightU D) (ode (weightU D) r p (weightF D)) := by
  rw [← trf_weighted,eventual_iff (weightU0 h)]

theorem long_jump_iff {m : ℕ} (hm : 2 ≤ m) (q : ℝ) (r : ℕ) (p : ℕ → Polynomial ℂ) :
    Eventual (weighted (D m q)) r p ↔
    IsPoly (weightU (D m q)) (ode (weightU (D m q)) r p (weightF (D m q))) :=
  weighted_iff (D_zero hm q) r p

#print axioms weighted_iff
#print axioms long_jump_iff
end LongJump

