import Width

/-! # Dimension bound for d Euler iterates and a polynomial inhomogeneity -/
noncomputable section
namespace LongJump
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false

namespace Dim
variable {K : Type} [CommRing K] [IsDomain K] {n d : ℕ}
theorem dependence₂ {ι : Type} [Fintype ι] (P : ι → K[X]) (Q : Fin n → K[X])
    (hp : ∀ i, (P i).natDegree ≤ d)
    (hq : ∀ i : Fin n, i.val + (Q i).natDegree ≤ d)
    (hz : ∀ i, (Q i).coeff 0 ≠ 0) (hc : d+1 < Fintype.card ι+n) :
    ∃ (a : ι → K) (b : Fin n → K), (∃ i, a i ≠ 0) ∧
      (∑ i, C (a i) * P i) + (∑ i, C (b i) * (X^(i:ℕ)*Q i)) = 0 := by
  let v : (ι ⊕ Fin n) → K[X] := Sum.elim P (fun i => X^(i:ℕ)*Q i)
  have hv (i : ι ⊕ Fin n) : v i ∈ degreeLT K (d+1) := by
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
  let w : (ι ⊕ Fin n) → degreeLT K (d+1) := fun i => ⟨v i,hv i⟩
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
  have ha (i : ι) : c (.inl i) = 0 :=
    Classical.byContradiction (fun hi => hah ⟨i,hi⟩)
  simp only [ha,map_zero,zero_mul,Finset.sum_const_zero,zero_add] at h
  have hb := triangular Q hz (fun i => c (.inr i)) h
  obtain ⟨i,hi⟩ := hw
  cases i with
  | inl i => exact hi (ha i)
  | inr i => exact hi (hb i)


end Dim

theorem product_degree {P H M : ℂ[X]} {d L : ℕ}
    (hp : P.natDegree ≤ d) (hh : H.natDegree ≤ d) (hm : M.natDegree ≤ L)
    (r i : ℕ) (hi : i ≤ r) :
    (H^i * P^(r-i) * M).natDegree ≤ r*d + L := by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add _ hm
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add (natDegree_pow_le_of_le _ hh) (natDegree_pow_le_of_le _ hp)).trans
  rw [← Nat.add_mul,Nat.add_sub_of_le hi]

theorem dim_rel {P H M : ℂ[X]} {d : ℕ}
    (hp : P.natDegree ≤ d) (hh : H.natDegree ≤ d)
    (hp0 : P.eval 0=0) (hp1 : (derivative P).eval 0 = 1)
    (hh0 : H.eval 0=1) (hm0 : M.eval 0=1)
    (A : ℕ → ℂ[X]) :
    ∃ (r : ℕ) (a : Fin (r+1) → Fin d → ℂ) (b : Fin (r+1) → ℂ),
      (∃ i k, a i k ≠ 0) ∧
      (∑ i, ∑ k, C (a i k) * (H^i.val * P^(r-i.val) * A k.val)) +
       (∑ i, C (b i) * (H^(r-i.val)*P^i.val*M)) = 0 := by
  let L := M.natDegree + ∑ k : Fin d, (A k.val).natDegree
  let r := L+1
  have am : M.natDegree ≤ L := by unfold L;omega
  have aa (i : Fin d) : (A i.val).natDegree ≤ L := by
    apply le_trans _ (Nat.le_add_left _ _)
    exact Finset.single_le_sum (f:=fun k : Fin d => (A k.val).natDegree)
      (fun k _ => Nat.zero_le _) (Finset.mem_univ i)
  have pp : X * P.divX = P := by
    simpa only [coeff_zero_eq_eval_zero,hp0,map_zero,add_zero] using X_mul_divX_add P
  have p1 : P.divX.eval 0=1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_divX]
    rw [← coeff_zero_eq_eval_zero,coeff_derivative] at hp1
    simpa using hp1
  let U : Fin (r+1) × Fin d → ℂ[X] := fun i =>
    H^i.1.val * P^(r-i.1.val) * A i.2.val
  let V : Fin (r+1) → ℂ[X] := fun i => H^(r-i.val)*P.divX^i.val*M
  have ev (i : Fin (r+1)) : (V i).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp [V,hh0,p1,hm0]
  have eqv (i : Fin (r+1)) :
      X^i.val * V i = H^(r-i.val)*P^i.val*M := by
    calc
      _ = H^(r-i.val)*(X*P.divX)^i.val*M := by unfold V;rw [mul_pow];ring
      _ = _ := by rw [pp]
  have du (i : Fin (r+1) × Fin d) : (U i).natDegree ≤ r*d+L :=
    product_degree hp hh (aa i.2) _ _ (by omega)
  have dv (i : Fin (r+1)) : i.val + (V i).natDegree ≤ r*d+L := by
    have h := product_degree hp hh am r (r-i.val) (by omega)
    rw [Nat.sub_sub_self (by omega : i.val ≤ r),← eqv i,
      natDegree_mul (pow_ne_zero _ X_ne_zero)
        (by intro e;have := ev i;simp [e] at this),natDegree_X_pow] at h
    exact h
  have hc : r*d+L+1 < Fintype.card (Fin (r+1) × Fin d) + (r+1) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.add_mul r 1 d,one_mul]
    unfold r
    omega
  obtain ⟨a,b,⟨i,hi⟩,h⟩ := Dim.dependence₂ U V du dv ev hc
  refine ⟨r,fun j k => a (j,k),b,⟨i.1,i.2,hi⟩,?_⟩
  rw [Fintype.sum_prod_type] at h
  simp only [eqv,U] at h
  exact h

#print axioms dim_rel
end LongJump

