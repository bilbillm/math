import RationalOrder
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Algebra.Rat

/-!
# No eventual recurrence of width at most two over the complex numbers
A coefficientwise rational-linear projection descends any such recurrence to ℚ.
-/
noncomputable section
namespace A137644Minimal
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

def aC (n : ℕ) : ℂ := A137644.a n

def proj (L : Module.Dual ℚ ℂ) (p : ℂ[X]) : ℚ[X] :=
  ∑ i ∈ p.support, C (L (p.coeff i)) * X ^ i

theorem proj_mul (L : Module.Dual ℚ ℂ) (z : ℂ) (t : ℚ) :
    L (z * (t:ℂ)) = L z * t := by
  rw [mul_comm, mul_comm (L z)]
  simpa [Algebra.smul_def] using L.map_smul t z

theorem proj_eval (L : Module.Dual ℚ ℂ) (p : ℂ[X]) (n : ℕ) :
    (proj L p).eval (n:ℚ) = L (p.eval (n:ℂ)) := by
  unfold proj
  rw [eval_finsetSum, show p.eval (n:ℂ) = _ from eval_eq_sum, sum_def, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_X]
  have he : (↑((n:ℚ)^i) : ℂ) = (n:ℂ)^i := by
    change algebraMap ℚ ℂ ((n:ℚ)^i) = (n:ℂ)^i
    rw [map_pow,map_natCast]
  rw [← proj_mul,he]

theorem proj_zero (p : ℂ[X]) (h : ∀ L : Module.Dual ℚ ℂ, proj L p = 0) : p = 0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective
    (show Function.Injective (fun k : ℕ => (k:ℂ)) from Nat.cast_injective)).mono
  rintro _ ⟨n,rfl⟩
  simp only [Set.mem_ofPred_eq, eval_zero]
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro L
  rw [← proj_eval, h L, eval_zero]

theorem proj_term (L : Module.Dual ℚ ℂ) (p : ℂ[X]) (n i : ℕ) :
    L (p.eval (n:ℂ)*aC i) = (proj L p).eval (n:ℚ)*aQ i := by
  rw [proj_eval]
  simpa [aQ,aC] using (proj_mul L (p.eval (n:ℂ)) (aQ i))

theorem two_zero_complex {u v w : ℂ[X]} (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → u.eval (n:ℂ)*aC n + v.eval (n:ℂ)*aC (n+1) +
      w.eval (n:ℂ)*aC (n+2) = 0) : u=0 ∧ v=0 ∧ w=0 := by
  have aux (L : Module.Dual ℚ ℂ) : proj L u = 0 ∧ proj L v = 0 ∧ proj L w = 0 := by
    apply two_zero
    refine ⟨N,?_⟩
    intro n hn
    have e := congrArg (fun z : ℂ => L z) (h n hn)
    simpa only [map_add,map_zero,proj_term] using e
  exact ⟨proj_zero u (fun L => (aux L).1), proj_zero v (fun L => (aux L).2.1),
    proj_zero w (fun L => (aux L).2.2)⟩

/-- P outside [0,r] is ignored. The relation need only hold from some N on. -/
def Rec (P : ℕ → ℂ[X]) (r : ℕ) : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∑ j ∈ Finset.range (r+1), (P j).eval (n:ℂ)*aC (n+j) = 0

/-- A normalized recurrence of exact width r and coefficient degree at most h. -/
def Fits (r h : ℕ) : Prop := ∃ P : ℕ → ℂ[X], P 0 ≠ 0 ∧ P r ≠ 0 ∧
    (∀ i ≤ r, (P i).natDegree ≤ h) ∧ Rec P r

theorem short_zero {P : ℕ → ℂ[X]} {r : ℕ} (h : Rec P r) (hr : r ≤ 2) : P 0 = 0 := by
  obtain ⟨N,H⟩ := h
  rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
  · exact (two_zero_complex (u:=P 0) (v:=0) (w:=0) N (by
      intro n hn; simpa [Finset.sum_range_succ] using H n hn)).1
  · exact (two_zero_complex (u:=P 0) (v:=P 1) (w:=0) N (by
      intro n hn; simpa [Finset.sum_range_succ] using H n hn)).1
  · exact (two_zero_complex (u:=P 0) (v:=P 1) (w:=P 2) N (by
      intro n hn; simpa [Finset.sum_range_succ] using H n hn)).1

theorem width_ge_three {r h : ℕ} (H : Fits r h) : 3 ≤ r := by
  obtain ⟨P,hP,_,_,hR⟩ := H
  by_contra ht
  exact hP (short_zero hR (by omega))

#print axioms two_zero_complex
#print axioms width_ge_three
end A137644Minimal

