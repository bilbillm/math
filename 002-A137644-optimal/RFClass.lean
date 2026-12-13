import RFLower
import Degree

/-!
# Sharp separate minima for every positive weight and integer jump length
-/
noncomputable section
namespace LongJump
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem long_jump_lower {m r h : ℕ} {q : ℝ} (hm : 2 ≤ m) (hq : 0 < q)
    (hr : HasRelation (weighted (D m q)) r h) :
    target m q ≤ r ∧ target m q - 1 ≤ h := by
  obtain ⟨P,e,he,_,heq,_,_,hp,hp',hs,_,hd⟩ := profile hm hq
  have h0 : 2 ≤ target m q := by unfold target; split <;> omega
  have h1 : P.natDegree=target m q - 1 + 1 := by omega
  have h2 := RF.simple_lower he (D_zero hm q) heq h1 (by omega) hs hp hp' hr
  omega

/-- Both minima are attained, possibly by different relations, and every
    eventually valid nonzero relation over ℂ[n] satisfies both lower bounds. -/
theorem exact_minima {m : ℕ} {q : ℝ} (hm : 2 ≤ m) (hq : 0 < q) :
    (∃ h, HasRelation (weighted (D m q)) (target m q) h) ∧
    (∃ r, HasRelation (weighted (D m q)) r (target m q - 1)) ∧
    (∀ r h, HasRelation (weighted (D m q)) r h →
      target m q ≤ r ∧ target m q - 1 ≤ h) := by
  obtain ⟨r,hr,h,hrel⟩ := long_jump_upper hm hq
  have he : r=target m q := le_antisymm hr (long_jump_lower hm hq hrel).1
  subst r
  exact ⟨⟨h,hrel⟩,long_jump_degree_upper hm hq,fun _ _ => long_jump_lower hm hq⟩

#print axioms long_jump_lower
#print axioms exact_minima
end LongJump
