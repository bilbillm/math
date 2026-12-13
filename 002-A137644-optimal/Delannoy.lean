import GeneralMinima

/-! # Zero long-jump weight: the central Delannoy baseline -/
noncomputable section
namespace LongJump
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem delannoy_minima (m : ℕ) :
    (∃ h, HasRelation (weighted (D m 0)) 2 h) ∧
    (∃ r, HasRelation (weighted (D m 0)) r 1) ∧
    (∀ r h, HasRelation (weighted (D m 0)) r h → 2 ≤ r ∧ 1 ≤ h) := by
  let P : ℂ[X] := X*(1-X)
  have dn : (1-X:ℂ[X]).natDegree=1 := by
    rw [← neg_sub X 1,natDegree_neg,← map_one (C : ℂ →+* ℂ[X]),natDegree_X_sub_C]
  have dn' : (1-X:ℂ[X]) ≠ 0 := by intro h;simp [h] at dn
  have dP : P.natDegree=2 := by rw [show P=X*(1-X) from rfl,natDegree_mul X_ne_zero dn',natDegree_X,dn]
  have hs : P.Separable := by
    rw [Polynomial.Separable,Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro a
    simp only [P,derivative_mul,derivative_X,derivative_sub,
      map_mul,map_sub,map_one,aeval_X]
    by_cases e : a*(1-a) = 0
    · rcases mul_eq_zero.mp e with h|h
      · subst a;norm_num
      · rw [← sub_eq_zero.mp h];norm_num
    exact Or.inl e
  have h := general_minima (D:=(1-X:ℂ[X])) (P:=P) (e:=1) (by simp)
    (by omega) (Or.inr rfl) (by simp [P]) (by norm_num [P]) (by simp)
  rw [count_roots hs,dP] at h
  simpa [D] using h

#print axioms delannoy_minima
end LongJump
