import RFOps
import Width

/-! # An arbitrary recurrence gives a rational differential identity -/
noncomputable section
namespace LongJump.RF
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def Eqn (x f : V) (r h : ℕ) : Prop :=
  ∃ p : ℕ → ℂ[X], p r ≠ 0 ∧ (∀ j ≤ r, (p j).natDegree ≤ h) ∧
    (∑ j ∈ Finset.range (r+1), op x (p j) (x^j*f)) ∈ Reg x

lemma link_op {u G : PS} {x g : V}
    (hθ : ∀ {A : PS} {b : V}, Link A b → Link (theta u A) (E x b))
    (h : Link G g) (p : ℂ[X]) : Link (actor u p G) (op x p g) := by
  rw [actor,op_supp]
  refine Link.sum (fun i => (Link.const _).mul ?_)
  induction i with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact hθ ih

theorem equation {D : ℂ[X]} (hd : D.eval 0=1) {r h : ℕ}
    (hrel : HasRelation (weighted D) r h) :
    Eqn (mapR D) (mapF (mapR D)) r h := by
  obtain ⟨p,h0,_,hp,hev⟩ := hrel
  obtain ⟨M,b,he⟩ := (weighted_iff hd r p).mp hev
  obtain ⟨_,hx,hf,hθ⟩ := bridge hd
  let x := mapR D
  let f := mapF x
  let q := fun j : ℕ => (p j).comp (X - C (r:ℂ))
  refine ⟨fun j => q (r-j),?_,?_,?_⟩
  · change q (r-r) ≠ 0
    rw [Nat.sub_self]
    exact shift_ne h0 _
  · intro i hi
    dsimp [q]
    rw [natDegree_comp,natDegree_X_sub_C,mul_one]
    exact hp (r-i) (by omega)
  · have H : Link (ode (weightU D) r p (weightF D))
        (∑ j ∈ Finset.range (r+1), op x (q j) (x^(r-j)*f)) :=
      Link.sum (fun j => link_op hθ ((hx.pow (r-j)).mul hf) (q j))
    rw [he] at H
    have J : Link (∑ i ∈ Finset.range M, PowerSeries.C (b i)*R (weightU D)^i)
        (∑ i ∈ Finset.range M, cc (b i)*x^i) :=
      Link.sum (fun i => (Link.const (b i)).mul (hx.pow i))
    have H' := H.eq J
    have rev := Finset.sum_range_reflect (fun j => op x (q (r-j)) (x^j*f)) (r+1)
    change (∑ j ∈ Finset.range (r+1), op x (q (r-j)) (x^j*f)) ∈ Reg x
    rw [← rev,show (∑ j ∈ Finset.range (r+1),
        op x (q (r-(r+1-1-j))) (x^(r+1-1-j)*f)) =
        ∑ j ∈ Finset.range (r+1), op x (q j) (x^(r-j)*f) from by
          apply Finset.sum_congr rfl
          intro i hi
          have := Finset.mem_range.mp hi
          rw [Nat.add_sub_cancel,Nat.sub_sub_self (by omega)]]
    rw [H']
    exact Submodule.sum_mem _ (fun i _ => reg_mul (reg_const x _) (reg_pow x _))

#print axioms equation
end LongJump.RF
