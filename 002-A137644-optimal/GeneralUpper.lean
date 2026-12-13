import Radical

/-! # Polynomial certificates after cancelling the repeated factor -/
noncomputable section
namespace LongJump.Cert
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
variable {D P H : N} {r d : ℕ}

def redLow (U : Reduction D P H r) (k : ℕ) : T :=
  C (k:N)*liftP U.A - C (X+(r:N))*liftP U.B +
    C (1-(r:N))*liftP U.V - liftP U.Z

lemma redBound (U : Reduction D P H r) (k : ℕ) : (redLow U k).natDegree ≤ r := by
  have aux (F : N) (c : N) (h : F.natDegree ≤ r) :
      (C c * liftP F).natDegree ≤ r :=
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans h)
  apply (natDegree_sub_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans ?_) (natDegree_map_le.trans U.dz)
  exact max_le ((natDegree_sub_le _ _).trans (max_le (aux _ _ U.db) (aux _ _ U.dj)))
    (aux _ _ U.dw)

lemma redNonzero (U : Reduction D P H r)
    (hd : D.eval 0=1) (hp : P.eval 0=0) (hh : H.eval 0=1) (k : ℕ) :
    (redLow U k).coeff 0 ≠ 0 := by
  have hB : U.B.eval 0 ≠ 0 := by
    intro h0
    have h := congrArg (fun p : N => p.eval 0) U.middle
    simp [J,hd,hp,hh,h0] at h
  have e (F : N) : (liftP F).eval 0 = C (F.eval 0) := by
    rw [← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero,liftP,coeff_map]
  rw [coeff_zero_eq_eval_zero]
  simp only [redLow,eval_add,eval_mul,eval_sub,eval_C,e]
  intro hz
  have c := congrArg (fun p : N => p.coeff 1) hz
  simp only [coeff_sub,coeff_add,coeff_mul_C] at c
  simp [coeff_natCast_ite,coeff_one] at c
  exact hB c

lemma redKernel (U : Reduction D P H r)
    (hd : D.eval 0=1) (hp : P.eval 0=0) (hh : H.eval 0=1)
    (hP : P.natDegree ≤ d) (hH : H.natDegree ≤ d) (hd' : 0 < d) :
    ∃ (a : Fin (r+1) → N) (b : Fin (r*d-r+1) → N), (∃ i, a i ≠ 0) ∧
      (∑ i, C (a i) * step P H r i) +
        (∑ k, C (b k) * (X^(k:ℕ)*redLow U k)) = 0 := by
  have hrd : r ≤ r*d := Nat.le_mul_of_pos_right r hd'
  apply dependence (d:=r*d) (fun i : Fin (r+1) => step P H r i)
    (fun k : Fin (r*d-r+1) => redLow U k)
  · intro i
    apply natDegree_map_le.trans
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add (natDegree_pow_le_of_le _ hH) (natDegree_pow_le_of_le _ hP)).trans
    rw [← Nat.add_mul,Nat.add_sub_of_le (by omega : i.val ≤ r)]
  · intro i
    have := redBound U i
    omega
  · exact fun i => redNonzero U hd hp hh _
  · omega

#print axioms redKernel
end LongJump.Cert
