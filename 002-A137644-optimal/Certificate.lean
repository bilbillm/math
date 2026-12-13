import UpperAux
import RecurrenceODE

/-! # A uniform certificate with a polynomial indeterminate for the index -/
noncomputable section
namespace LongJump.Cert
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option linter.unusedSimpArgs false

abbrev N := Polynomial ℂ
abbrev T := Polynomial N

/-- X in the outer polynomial is the variable t; the inner X stands for n. -/
def liftP (F : N) : T := F.map (C : ℂ →+* N)
def J (D P H : N) : N := D*H + X*derivative D*H - P
def W (D H : N) : N := X*derivative H*D
def step (P H : N) (d i : ℕ) : T := liftP (H^i * P^(d-i))
def low (D P H : N) (d k : ℕ) : T :=
  C (k : N) * liftP (D*H) - C (X+(d:N)) * liftP (J D P H) +
    C (1-(d:N)) * liftP (W D H)

theorem x_deriv_le (F : N) : (X * derivative F).natDegree ≤ F.natDegree := by
  by_cases hz : F.natDegree = 0
  · simp [derivative_of_natDegree_zero hz]
  apply natDegree_mul_le.trans
  rw [natDegree_X]
  have := natDegree_derivative_lt hz
  omega

theorem low_bound {d : ℕ} {D P H : N}
    (hd : D.natDegree + H.natDegree ≤ d) (hp : P.natDegree ≤ d) (k : ℕ) :
    (low D P H d k).natDegree ≤ d := by
  have aux (F : N) (c : N) (h : F.natDegree ≤ d) :
      (C c * liftP F).natDegree ≤ d :=
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans h)
  have hd' := (natDegree_mul_le (p:=D) (q:=H)).trans hd
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_sub_le _ _).trans (max_le (aux _ _ hd') (aux _ _ ?_)))
    (aux _ _ ?_)
  · apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_add_le _ _).trans (max_le hd' ?_)) hp
    exact natDegree_mul_le.trans ((Nat.add_le_add_right (x_deriv_le D) _).trans hd)
  · apply natDegree_mul_le.trans
    exact (Nat.add_le_add_right (x_deriv_le H) _).trans ((Nat.add_comm _ _).trans_le hd)

theorem low_nonzero {D P H : N} (hD : D.eval 0=1) (hP : P.eval 0=0)
    (hH : H.eval 0=1) (d k : ℕ) : (low D P H d k).coeff 0 ≠ 0 := by
  have e (F : N) : (liftP F).eval 0 = C (F.eval 0) := by
    rw [← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,liftP,coeff_map]
  rw [coeff_zero_eq_eval_zero]
  simp only [low,eval_add,eval_mul,eval_sub,eval_C,e]
  simp only [J,W,eval_add,eval_sub,eval_mul,eval_X,hD,hP,hH,zero_mul,one_mul,
    add_zero,sub_zero,map_zero,map_one,mul_one]
  intro hz
  have c := congrArg (fun p : N => p.coeff 1) hz
  simp [coeff_sub,coeff_add,coeff_natCast_ite] at c

theorem step_bound {d i : ℕ} {P H : N} (hi : i ≤ d)
    (hP : P.natDegree ≤ d) (hH : H.natDegree ≤ d) :
    (step P H d i).natDegree ≤ d*d := by
  apply natDegree_map_le.trans
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add (natDegree_pow_le_of_le _ hH) (natDegree_pow_le_of_le _ hP)).trans
  rw [← Nat.add_mul,Nat.add_sub_of_le hi]

theorem kernel {D P H : N} (hD : D.eval 0=1) (hP : P.eval 0=0)
    (hH : H.eval 0=1) {d : ℕ} (hd : D.natDegree + H.natDegree ≤ d)
    (hp : P.natDegree ≤ d) :
    ∃ (a : Fin (d+1) → N) (b : Fin (d*d-d+1) → N), (∃ i, a i ≠ 0) ∧
      (∑ i, C (a i) * step P H d i) +
        (∑ k, C (b k) * (X^(k:ℕ)*low D P H d k)) = 0 := by
  have hdd : d ≤ d*d := Nat.le_mul_self d
  apply dependence (d:=d*d) (fun i : Fin (d+1) => step P H d i)
    (fun k : Fin (d*d-d+1) => low D P H d k)
  · intro i
    exact step_bound (by omega) hp (by omega)
  · intro i
    have := low_bound hd hp i
    omega
  · exact fun i => low_nonzero hD hP hH _ _
  · omega

#print axioms kernel
end LongJump.Cert

