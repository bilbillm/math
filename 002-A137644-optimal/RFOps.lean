import RFLink
/-! # The polynomial calculus of the Euler operator -/
noncomputable section
namespace LongJump.RF
open Polynomial Module
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def op (x : V) : ℂ[X] →ₐ[ℂ] End ℂ V := aeval (E x).toLinearMap
variable {x : V}

@[simp] theorem op_C (x g : V) (a : ℂ) : op x (C a) g = cc a * g := by
  rw [op,aeval_C]
  change a • g = _
  rw [Algebra.smul_def]
@[simp] theorem op_X (x g : V) : op x X g = E x g := by rw [op,aeval_X];rfl
theorem op_pow (x g : V) (k : ℕ) : op x (X^k) g = (E x)^[k] g := by
  rw [map_pow,pow_apply_eq_iterate,op,aeval_X]
  rfl
theorem op_mul (x g : V) (p q : ℂ[X]) : op x (p*q) g = op x p (op x q g) := by
  rw [map_mul,mul_apply_eq_comp]
theorem op_add (x g : V) (p q : ℂ[X]) : op x (p+q) g = op x p g + op x q g := by
  rw [map_add,LinearMap.add_apply]

theorem op_range (x g : V) {p : ℂ[X]} {d : ℕ} (h : p.natDegree < d) :
    op x p g = ∑ k ∈ Finset.range d, cc (p.coeff k) * (E x)^[k] g := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' h]
  simp only [map_sum,LinearMap.sum_apply,op_mul,op_C,op_pow]

theorem op_supp (x g : V) (p : ℂ[X]) :
    op x p g = ∑ k ∈ p.support, cc (p.coeff k) * (E x)^[k] g := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  simp only [map_sum,LinearMap.sum_apply,op_mul,op_C,op_pow]

theorem op_comm (x g : V) (p q : ℂ[X]) : op x p (op x q g) = op x q (op x p g) := by
  rw [← op_mul,mul_comm,op_mul]

theorem op_move (hx : diff x ≠ 0) (g : V) (p : ℂ[X]) (i : ℕ) :
    op x p (x^i*g) = x^i * op x (p.comp (X+C (i:ℂ))) g := by
  induction p using Polynomial.induction_on with
  | C a => simp only [C_comp,op_C]; ring
  | add p q hp hq => rw [op_add,hp,hq,add_comp,op_add,mul_add]
  | monomial k a ih =>
    have he : E x (x^i) = (i:V)*x^i := by
      rw [Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,E_self hx]
      cases i with
      | zero => simp
      | succ i => rw [Nat.succ_sub_one,pow_succ]
    rw [pow_succ',mul_left_comm,op_mul,op_X,ih,Derivation.leibniz,smul_eq_mul,
      smul_eq_mul,he,mul_comp X (C a * X^k),X_comp,op_mul,op_add,op_X,op_C,map_natCast,map_natCast]
    ring

theorem op_move_back (hx : diff x ≠ 0) (g : V) (p : ℂ[X]) :
    x * op x p g = op x (p.comp (X - C 1)) (x*g) := by
  have h := op_move hx g (p.comp (X - C 1)) 1
  rw [comp_assoc,sub_comp,X_comp,C_comp,Nat.cast_one,add_sub_cancel_right,comp_X,pow_one] at h
  exact h.symm

lemma shift_ne {p : ℂ[X]} (hp : p ≠ 0) (a : ℂ) :
    p.comp (X - C a) ≠ 0 := by
  rw [sub_eq_add_neg,← map_neg]
  exact comp_X_add_C_ne_zero_iff.mpr hp

def Reg (x : V) : Submodule ℂ V := LinearMap.range (aeval x : ℂ[X] →ₐ[ℂ] V).toLinearMap

lemma reg_iff {g : V} : g ∈ Reg x ↔ ∃ p : ℂ[X], aeval x p = g := Iff.rfl
lemma reg_const (x : V) (a : ℂ) : cc a ∈ Reg x := reg_iff.mpr ⟨C a,aeval_C x a⟩
lemma reg_pow (x : V) (i : ℕ) : x^i ∈ Reg x := reg_iff.mpr ⟨X^i,by simp⟩
lemma reg_mul {g f : V} (h : g ∈ Reg x) (k : f ∈ Reg x) : g*f ∈ Reg x := by
  obtain ⟨p,rfl⟩ := reg_iff.mp h
  obtain ⟨q,rfl⟩ := reg_iff.mp k
  exact reg_iff.mpr ⟨p*q,map_mul _ _ _⟩
lemma reg_E (hx : diff x ≠ 0) {g : V} (h : g ∈ Reg x) : E x g ∈ Reg x := by
  obtain ⟨p,rfl⟩ := reg_iff.mp h
  rw [Derivation.map_aeval,E_self hx,smul_eq_mul]
  exact reg_iff.mpr ⟨derivative p*X,by simp⟩

lemma reg_op (hx : diff x ≠ 0) (p : ℂ[X]) {g : V} (h : g ∈ Reg x) :
    op x p g ∈ Reg x := by
  rw [op_supp]
  apply Submodule.sum_mem
  intro i _
  apply reg_mul (reg_const x _)
  suffices ∀ n : ℕ, (E x)^[n] g ∈ Reg x from this i
  intro n
  induction n with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact reg_E hx ih

#print axioms op_move
end LongJump.RF
