import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Parameter geometry of the weighted long-jump family
These lemmas classify cancellation and count distinct roots for arbitrary
integer height m ≥ 2 and real weight q > 0. They do not assert that the
calculated degrees are minimum recurrence widths.
-/
noncomputable section
namespace LongJump
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

def D (m : ℕ) (q : ℝ) : ℂ[X] := 1 - X - C (q:ℂ) * X^m
def raw (m : ℕ) (q : ℝ) : ℂ[X] := X * D m q

variable {m : ℕ} {q : ℝ}

@[simp] theorem evalD (m : ℕ) (q : ℝ) (z : ℂ) :
    (D m q).eval z = 1 - z - (q:ℂ)*z^m := by simp [D]

@[simp] theorem evalD' (m : ℕ) (q : ℝ) (z : ℂ) :
    (derivative (D m q)).eval z =
      -1 - (q:ℂ) * ((m:ℂ)*z^(m-1)) := by
  simp [D,derivative_mul,derivative_X_pow]

theorem evalD'' (m : ℕ) (q : ℝ) (z : ℂ) :
    (derivative (derivative (D m q))).eval z =
      -((q:ℂ) * ((m:ℂ) * (((m-1:ℕ):ℂ)*z^(m-2)))) := by
  simp [D,derivative_mul,derivative_X_pow,Nat.sub_sub]

@[simp] theorem evalRaw (m : ℕ) (q : ℝ) (z : ℂ) :
    (raw m q).eval z = z * (D m q).eval z := by rw [raw,eval_mul,eval_X]

theorem evalRaw' (m : ℕ) (q : ℝ) (z : ℂ) :
    (derivative (raw m q)).eval z =
      (D m q).eval z + z * (derivative (D m q)).eval z := by
  simp only [raw,derivative_mul,derivative_X,one_mul,eval_add,eval_mul,eval_X]

theorem evalRaw'' (m : ℕ) (q : ℝ) (z : ℂ) :
    (derivative (derivative (raw m q))).eval z =
      2 * (derivative (D m q)).eval z + z * (derivative (derivative (D m q))).eval z := by
  simp only [raw,derivative_mul,derivative_X,one_mul,map_add,eval_add,eval_mul,eval_X]
  ring

theorem degreeD (hm : 2 ≤ m) (hq : 0 < q) : (D m q).natDegree = m := by
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h := natDegree_C_mul_X_pow m (q:ℂ) hq'
  have h1 : (1 - X : ℂ[X]).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    simp
  rw [D, natDegree_sub_eq_right_of_natDegree_lt (h1.trans_lt (by omega :
    1 < (C (q:ℂ)*X^m).natDegree)),h]

theorem D_zero (hm : 2 ≤ m) (q : ℝ) : (D m q).eval 0 = 1 := by
  simp [zero_pow (by omega : m ≠ 0)]

theorem raw_ne (hm : 2 ≤ m) (q : ℝ) : raw m q ≠ 0 := by
  apply mul_ne_zero X_ne_zero
  intro h
  have h0 := D_zero hm q
  simp [h] at h0

theorem degreeRaw (hm : 2 ≤ m) (hq : 0 < q) : (raw m q).natDegree = m+1 := by
  have h : D m q ≠ 0 := by
    intro h
    have h0 := D_zero hm q
    simp [h] at h0
  rw [raw,natDegree_mul X_ne_zero h, natDegree_X,degreeD hm hq,Nat.add_comm]

theorem simpleD (hm : 2 ≤ m) (hq : 0 < q) (z : ℂ) (hd : (D m q).eval z = 0) :
    (derivative (D m q)).eval z ≠ 0 := by
  intro hd'
  rw [evalD] at hd
  rw [evalD'] at hd'
  have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have nz : (m:ℂ)-1 ≠ 0 := by exact_mod_cast (sub_pos.mpr hm').ne'
  have hpow : z^m = z^(m-1)*z := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [hpow] at hd
  have hz : z = ((m:ℝ)/((m:ℝ)-1) : ℝ) := by
    push_cast
    apply (eq_div_iff nz).mpr
    linear_combination -(m:ℂ)*hd + z*hd'
  rw [hz] at hd'
  have bad : -1 - q*((m:ℝ)*((m:ℝ)/((m:ℝ)-1))^(m-1)) = 0 := by
    exact_mod_cast hd'
  have hp : 0 < (m:ℝ)-1 := by linarith
  have hl : 0 < q*((m:ℝ)*((m:ℝ)/((m:ℝ)-1))^(m-1)) := by positivity
  linarith

theorem simpleRaw (hm : 2 ≤ m) (hq : 0 < q) : (raw m q).Separable := by
  rw [Polynomial.Separable,Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro z
  simp only [coe_aeval_eq_eval,evalRaw,evalRaw']
  by_cases hz : z=0
  · subst z
    right
    simp only [D_zero hm,zero_mul,add_zero,ne_eq,one_ne_zero,not_false_eq_true]
  by_cases hd : (D m q).eval z = 0
  · right
    rw [hd,zero_add]
    exact mul_ne_zero hz (simpleD hm hq z hd)
  · exact Or.inl (mul_ne_zero hz hd)

theorem cancellation (m : ℕ) (hq : 0 < q) :
    (raw m q).eval (-1:ℂ) = 0 ↔ Even m ∧ q=2 := by
  rw [evalRaw,evalD,neg_one_pow_eq_ite]
  by_cases he : Even m
  · simp only [he,ite_true,true_and]
    constructor
    · intro hz
      have hc : (q:ℂ)=2 := by linear_combination hz
      exact_mod_cast hc
    · intro h
      subst q
      norm_num
  · have nh : (q:ℂ) ≠ -2 := by exact_mod_cast (show q ≠ -2 by linarith)
    simp only [he,ite_false,false_and,iff_false]
    intro hz
    apply nh
    linear_combination -hz

theorem cancel_dvd (m : ℕ) (hq : 0 < q) :
    X+1 ∣ raw m q ↔ Even m ∧ q=2 := by
  rw [← cancellation m hq]
  simpa [IsRoot] using (dvd_iff_isRoot (p:=raw m q) (a:=(-1:ℂ)))

theorem special (hm : 2 ≤ m) (he : Even m) {P : ℂ[X]}
    (hP : raw m 2 = (X+1)*P) :
    P.eval (-1:ℂ) = 1 - 2*(m:ℂ) ∧
      (derivative P).eval (-1:ℂ) = (m:ℂ)*((m:ℂ)+1)-1 := by
  have h1 : (-1:ℂ)^(m-1) = -1 := by
    have h := he.neg_one_pow (α:=ℂ)
    rw [show m=m-1+1 by omega,pow_succ] at h
    linear_combination -h
  have h2 : (-1:ℂ)^(m-2) = 1 := by
    rw [show m-1=m-2+1 by omega,pow_succ] at h1
    linear_combination -h1
  have h3 := evalRaw' m 2 (-1)
  have h4 := evalRaw'' m 2 (-1)
  rw [hP,evalD,evalD',h1,he.neg_one_pow] at h3
  rw [hP,evalD',evalD'',h1,h2,Nat.cast_sub (by omega : 1 ≤ m)] at h4
  simp [derivative_mul] at h3 h4
  constructor
  · linear_combination h3
  · linear_combination h4 / 2

theorem special_nonzero (hm : 2 ≤ m) (he : Even m) {P : ℂ[X]}
    (hP : raw m 2 = (X+1)*P) :
    P.eval (-1:ℂ) ≠ 0 ∧ (derivative P).eval (-1:ℂ) ≠ 0 := by
  obtain ⟨hp,hq⟩ := special hm he hP
  rw [hp,hq]
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  constructor
  · exact_mod_cast (show (1:ℝ)-2*m ≠ 0 by linarith)
  · exact_mod_cast (show (m:ℝ)*(m+1)-1 ≠ 0 by nlinarith)

theorem count_roots {P : ℂ[X]} (hs : P.Separable) :
    P.roots.toFinset.card = P.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs)]
  exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm

/-- The number that a general optimality theorem for rational maps would read
off from the reduced numerator. This definition itself makes no optimality claim. -/
def target (m : ℕ) (q : ℝ) : ℕ := if Even m ∧ q=2 then m else m+1

theorem profile (hm : 2 ≤ m) (hq : 0 < q) :
    ∃ (P : ℂ[X]) (e : ℕ),
      (e=0 ∨ e=1) ∧ (e=0 ↔ Even m ∧ q=2) ∧
      raw m q * (X+1)^e = P * (X+1) ∧
      P.eval 0 = 0 ∧ (derivative P).eval 0 = 1 ∧
      P.eval (-1:ℂ) ≠ 0 ∧ (e=0 → (derivative P).eval (-1:ℂ) ≠ 0) ∧
      P.Separable ∧ P.roots.toFinset.card = target m q ∧
      P.natDegree = target m q := by
  have hsep := simpleRaw hm hq
  have hdeg := degreeRaw hm hq
  have h0 : (raw m q).eval 0 = 0 := by simp
  have h1 : (derivative (raw m q)).eval 0 = 1 := by
    rw [evalRaw',D_zero hm,zero_mul,add_zero]
  by_cases h : Even m ∧ q=2
  · obtain ⟨P,hP⟩ := (cancel_dvd m hq).mpr h
    obtain ⟨he,rfl⟩ := h
    have hs : P.Separable := hsep.of_dvd ⟨X+1,by rw [hP,mul_comm]⟩
    obtain ⟨nz,nz'⟩ := special_nonzero hm he hP
    have hg : P.natDegree = m := by
      have hp : P ≠ 0 := by intro hp; simp [hp] at nz
      have hn : (X+1:ℂ[X]) ≠ 0 := by
        intro hz
        have ha := congrArg (eval (0:ℂ)) hz
        simp at ha
      have hj : (X+1 : ℂ[X]).natDegree = 1 := by simp
      rw [hP,natDegree_mul hn hp,hj] at hdeg
      omega
    rw [hP] at h0 h1
    simp [derivative_mul] at h0 h1
    refine ⟨P,0,Or.inl rfl,by simp [he],by simp [hP,mul_comm],h0,?_,nz,
      fun _ => nz',hs,?_,?_⟩
    · simpa [h0] using h1
    · rw [count_roots hs,hg]; simp [target,he]
    · simp [target,he,hg]
  · refine ⟨raw m q,1,Or.inr rfl,by simp [h],by simp,h0,h1,
      mt (cancellation m hq).mp h,by simp,hsep,?_,?_⟩
    · rw [count_roots hsep,hdeg]; simp [target,h]
    · simp [target,h,hdeg]

#print axioms simpleRaw
#print axioms special
#print axioms profile
end LongJump

