import Witnesses
import Mathlib.Tactic.Linarith

/-!
# A lower bound on coefficient degree for recurrences of arbitrary width
Eliminate the top index using the old recurrence. Certain roots of the
trailing coefficient cannot disappear, no matter how many shifts are used.
-/
noncomputable section
namespace A137644Minimal
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

theorem rec_combine {P Q : ℕ → ℂ[X]} {r : ℕ}
    (p : Rec P r) (q : Rec Q r) (s t : ℂ[X]) :
    Rec (fun i => s * P i - t * Q i) r := by
  obtain ⟨N,hp⟩ := p
  obtain ⟨M,hq⟩ := q
  refine ⟨max N M,?_⟩
  intro n hn
  simp only [eval_sub,eval_mul,sub_mul,mul_assoc,Finset.sum_sub_distrib,
    ← Finset.mul_sum,hp n (by omega),hq n (by omega),mul_zero,sub_zero]

theorem rec_shrink {P : ℕ → ℂ[X]} {r : ℕ}
    (p : Rec P (r+1)) (hz : P (r+1)=0) : Rec P r := by
  obtain ⟨N,hp⟩ := p
  refine ⟨N,?_⟩
  intro n hn
  simpa only [Finset.sum_range_succ,hz,eval_zero,zero_mul,add_zero] using hp n hn

theorem rec_cancel {P Q : ℕ → ℂ[X]} {r : ℕ}
    (p : Rec P (r+1)) (q : Rec Q (r+1)) :
    Rec (fun i => Q (r+1)*P i - P (r+1)*Q i) r := by
  apply rec_shrink (rec_combine p q _ _)
  exact sub_eq_zero.mpr (mul_comm _ _)

theorem mandatory_root {P : ℕ → ℂ[X]} {r : ℕ} (p : Rec P r) (z : ℂ)
    (ha : (Jc 0).eval z = 0)
    (hd : ∀ k : ℕ, k+3 ≤ r → (Jc 3).eval (z+(k:ℂ)) ≠ 0) :
    (P 0).eval z = 0 := by
  induction r generalizing P with
  | zero => rw [short_zero p (by omega),eval_zero]
  | succ r ih =>
    by_cases h : r < 2
    · rw [short_zero p (by omega),eval_zero]
    obtain ⟨k,rfl⟩ : ∃ k, r=k+2 := ⟨r-2,by omega⟩
    have h' := ih (rec_cancel p (rec_shJ k)) (fun j hj => hd j (by omega))
    have a : (shJ k 0).eval z = 0 := by
      cases k with
      | zero => simpa [shJ,eval_comp] using ha
      | succ k => simp [shJ]
    have b : (shJ k (k+2+1)).eval z ≠ 0 := by
      simpa [shJ,eval_comp,add_assoc] using hd k (by omega)
    rw [eval_sub,eval_mul,eval_mul,a,mul_zero,sub_zero] at h'
    exact (mul_eq_zero.mp h').resolve_left b

theorem lead_nonzero (t : ℚ)
    (h : 5*(t+2)*(t+3)*(70*t+97) ≠ 0) :
    (Jc 3).eval (algebraMap ℚ ℂ t) ≠ 0 := by
  have nz := (map_ne_zero_iff (algebraMap ℚ ℂ)
    (algebraMap ℚ ℂ).injective).mpr h
  simpa only [Jc,eval_mul,eval_add,eval_X,eval_ofNat,map_mul,map_add,map_ofNat] using nz

theorem root₁ {P : ℕ → ℂ[X]} {r : ℕ} (p : Rec P r) :
    (P 0).eval (-1:ℂ) = 0 := by
  apply mandatory_root p
  · norm_num [Jc]
  · intro k _
    rw [show (-1:ℂ)+(k:ℂ)=algebraMap ℚ ℂ ((-1:ℚ)+(k:ℚ)) by simp]
    apply lead_nonzero
    have hf : (0:ℚ) ≤ k := by positivity
    apply mul_ne_zero
    · apply mul_ne_zero
      · apply mul_ne_zero <;> linarith
      · linarith
    · linarith

theorem root₂ {P : ℕ → ℂ[X]} {r : ℕ} (p : Rec P r) :
    (P 0).eval (-3/2:ℂ) = 0 := by
  apply mandatory_root p
  · norm_num [Jc]
  · intro k _
    rw [show (-3/2:ℂ)+(k:ℂ)=algebraMap ℚ ℂ ((-3/2:ℚ)+(k:ℚ)) by
      rw [map_add,map_div₀,map_neg,map_ofNat,map_ofNat,map_natCast]]
    apply lead_nonzero
    have hf : (0:ℚ) ≤ k := by positivity
    apply mul_ne_zero
    · apply mul_ne_zero
      · apply mul_ne_zero <;> linarith
      · linarith
    · by_cases h0 : k=0
      · subst k; norm_num
      have hp : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      linarith

theorem root₃ {P : ℕ → ℂ[X]} (p : Rec P 3) :
    (P 0).eval (-167/70:ℂ) = 0 := by
  apply mandatory_root p
  · norm_num [Jc]
  · intro k hk
    have : k=0 := by omega
    subst k
    norm_num [Jc]

theorem degree_ge_two {r h : ℕ} (H : Fits r h) : 2 ≤ h := by
  obtain ⟨P,hP,_,hd,p⟩ := H
  by_contra ht
  apply hP
  classical
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ {(-1:ℂ),-3/2}
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact root₁ p
    · exact root₂ p
  · have hz := hd 0 (Nat.zero_le _)
    norm_num
    omega

theorem degree_at_three {h : ℕ} (H : Fits 3 h) : 3 ≤ h := by
  obtain ⟨P,hP,_,hd,p⟩ := H
  by_contra ht
  apply hP
  classical
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ {(-1:ℂ),-3/2,-167/70}
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact root₁ p
    · exact root₂ p
    · exact root₃ p
  · have hz := hd 0 (Nat.zero_le _)
    norm_num
    omega

/-- Attainability with both coordinates interpreted as budgets. -/
def Within (r h : ℕ) := ∃ r' h', r' ≤ r ∧ h' ≤ h ∧ Fits r' h'

/-- The exact Pareto frontier, for all orders and degrees with no cutoffs. -/
theorem pareto (r h : ℕ) :
    Within r h ↔ (3 ≤ r ∧ 3 ≤ h) ∨ (4 ≤ r ∧ 2 ≤ h) := by
  constructor
  · rintro ⟨r',h',hr,hh,hF⟩
    have hr' := width_ge_three hF
    have hh' := degree_ge_two hF
    by_cases e : r'=3
    · subst r'; have := degree_at_three hF; omega
    · omega
  · rintro (⟨hr,hh⟩|⟨hr,hh⟩)
    · exact ⟨3,3,hr,hh,fits33⟩
    · exact ⟨4,2,hr,hh,fits42⟩

#print axioms mandatory_root
#print axioms degree_ge_two
#print axioms degree_at_three
#print axioms pareto
end A137644Minimal

