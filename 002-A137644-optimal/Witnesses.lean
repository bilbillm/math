import ComplexOrder

/-! # The two achievable points: (3,3) and (4,2) -/
noncomputable section
namespace A137644Minimal
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

/-- The 2025 jOEIS relation in forward indexing. -/
def Jc : ℕ → ℂ[X]
  | 0 => -2 * (X+1) * (2*X+3) * (70*X+167)
  | 1 => 4 * (X+2) * (70*X^2+237*X+203)
  | 2 => -24 * (X+2) * (105*X^2+408*X+365)
  | 3 => 5 * (X+2) * (X+3) * (70*X+97)
  | _ => 0

/-- The Mathar relation at t=n+4. -/
def Mc : ℕ → ℂ[X]
  | 0 => -4 * (2*(X+4)-5) * (X+4-3)
  | 1 => -2 * (14*(X+4)+3) * (X+4-2)
  | 2 => 12 * (-3*(X+4)^2+21*(X+4)-26)
  | 3 => -2 * (157*(X+4)-66) * (X+4-1)
  | 4 => 45 * (X+4) * (X+4-1)
  | _ => 0

theorem sumJ (n : ℕ) :
    ∑ i ∈ Finset.range (3+1), (Jc i).eval (n:ℂ)*aC (n+i) = 0 := by
  have h := A137644.fischer (n+3) (by omega)
  unfold A137644.J at h
  simp only [Nat.add_sub_cancel, show n+3-2=n+1 by omega,
    show n+3-1=n+2 by omega] at h
  have e := congrArg (fun z : ℤ => (z:ℂ)) h
  push_cast at e
  simp [Finset.sum_range_succ,Jc,aC]
  linear_combination e

theorem sumM (n : ℕ) :
    ∑ i ∈ Finset.range (4+1), (Mc i).eval (n:ℂ)*aC (n+i) = 0 := by
  have h := A137644.mathar (n+4) (by omega)
  simp only [Nat.add_sub_cancel, show n+4-3=n+1 by omega,
    show n+4-2=n+2 by omega, show n+4-1=n+3 by omega] at h
  have e := congrArg (fun z : ℤ => (z:ℂ)) h
  push_cast at e
  simp [Finset.sum_range_succ,Mc,aC]
  linear_combination e

theorem fits33 : Fits 3 3 := by
  refine ⟨Jc,?_,?_,?_,⟨0,fun n _ => sumJ n⟩⟩
  · intro hz
    have h := congrArg (eval (0:ℂ)) hz
    norm_num [Jc] at h
  · intro hz
    have h := congrArg (eval (0:ℂ)) hz
    norm_num [Jc] at h
  · intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;>
      simp only [Jc] <;> compute_degree!

theorem fits42 : Fits 4 2 := by
  refine ⟨Mc,?_,?_,?_,⟨0,fun n _ => sumM n⟩⟩
  · intro hz
    have h := congrArg (eval (0:ℂ)) hz
    norm_num [Mc] at h
  · intro hz
    have h := congrArg (eval (0:ℂ)) hz
    norm_num [Mc] at h
  · intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      simp only [Mc] <;> compute_degree!

/-- Translate the known relation so its support is [k,k+3]. -/
def shJ (k i : ℕ) : ℂ[X] :=
  if k ≤ i then (Jc (i-k)).comp (X + C (k:ℂ)) else 0

theorem rec_shJ (k : ℕ) : Rec (shJ k) (k+3) := by
  refine ⟨0,?_⟩
  intro n _
  rw [Nat.add_assoc k 3 1,Finset.sum_range_add]
  have h : ∑ i ∈ Finset.range k, (shJ k i).eval (n:ℂ)*aC (n+i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [shJ,Nat.not_le.mpr (Finset.mem_range.mp hi)]
  rw [h,zero_add]
  simpa [shJ,eval_comp,add_assoc] using sumJ (n+k)

#print axioms fits33
#print axioms fits42
end A137644Minimal

