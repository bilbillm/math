import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A polynomial-kernel lemma over a domain
The vectors on one side have a triangular lowest-degree profile. Therefore
the null relation supplied by the dimension count must use the other side.
-/
noncomputable section
namespace LongJump
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {K : Type} [CommRing K] [IsDomain K] {m n d : ℕ}

theorem triangular (Q : Fin n → K[X]) (hq : ∀ i, (Q i).coeff 0 ≠ 0)
    (b : Fin n → K) (hb : ∑ i, C (b i) * (X^(i:ℕ) * Q i) = 0) :
    ∀ i, b i = 0 := by
  have h : ∀ k : ℕ, ∀ i : Fin n, (i:ℕ)=k → b i = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hi
      subst k
      have h' := congrArg (fun p : K[X] => p.coeff (i:ℕ)) hb
      simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow_mul',coeff_zero] at h'
      rw [Finset.sum_eq_single i] at h'
      · rw [ite_eq_left le_rfl,Nat.sub_self] at h'
        exact (mul_eq_zero.mp h').resolve_right (hq i)
      · intro j _ hne
        split
        · rw [ih j.val (by omega) j rfl,zero_mul]
        · exact mul_zero _
      · simp
  exact fun i => h i.val i rfl

theorem dependence (P : Fin m → K[X]) (Q : Fin n → K[X])
    (hp : ∀ i, (P i).natDegree ≤ d)
    (hq : ∀ i : Fin n, i.val + (Q i).natDegree ≤ d)
    (hz : ∀ i, (Q i).coeff 0 ≠ 0) (hc : d+1 < m+n) :
    ∃ (a : Fin m → K) (b : Fin n → K), (∃ i, a i ≠ 0) ∧
      (∑ i, C (a i) * P i) + (∑ i, C (b i) * (X^(i:ℕ)*Q i)) = 0 := by
  let v : (Fin m ⊕ Fin n) → K[X] := Sum.elim P (fun i => X^(i:ℕ)*Q i)
  have hv (i : Fin m ⊕ Fin n) : v i ∈ degreeLT K (d+1) := by
    have h : (v i).natDegree ≤ d := by
      cases i with
      | inl i => exact hp i
      | inr i =>
        change (X^(i:ℕ) * Q i).natDegree ≤ d
        apply natDegree_mul_le.trans
        rw [natDegree_X_pow]
        exact hq i
    exact mem_degreeLT.mpr (degree_le_natDegree.trans_lt
      (by exact_mod_cast (show (v i).natDegree < d+1 by omega)))
  let w : (Fin m ⊕ Fin n) → degreeLT K (d+1) := fun i => ⟨v i,hv i⟩
  have hn : ¬ LinearIndependent K w := by
    intro h
    have H := (degreeLT.basis K (d+1)).card_le_card_of_linearIndependent h
    simp only [Fintype.card_sum,Fintype.card_fin] at H
    omega
  obtain ⟨c,he,hw⟩ := Fintype.not_linearIndependent_iff.mp hn
  have h := congrArg ((degreeLT K (d+1)).subtype) he
  rw [map_sum,map_zero] at h
  simp only [map_smul] at h
  simp only [w,Submodule.subtype_apply,smul_eq_C_mul,
    Fintype.sum_sum_type,v,Sum.elim_inl,Sum.elim_inr] at h
  refine ⟨fun i => c (.inl i),fun i => c (.inr i),?_,h⟩
  by_contra hah
  have ha (i : Fin m) : c (.inl i) = 0 :=
    Classical.byContradiction (fun hi => hah ⟨i,hi⟩)
  simp only [ha,map_zero,zero_mul,Finset.sum_const_zero,zero_add] at h
  have hb := triangular Q hz (fun i => c (.inr i)) h
  obtain ⟨i,hi⟩ := hw
  cases i with
  | inl i => exact hi (ha i)
  | inr i => exact hi (hb i)

#print axioms dependence
end LongJump

