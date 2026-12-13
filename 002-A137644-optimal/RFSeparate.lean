import RFBasis

/-! # Excluding functions of small relative degree by specialization -/
noncomputable section
namespace LongJump.RF
open Polynomial Place
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

lemma mult_total (p : ℂ[X]) :
    ∑ a ∈ p.roots.toFinset, p.rootMultiplicity a = p.natDegree := by
  simp only [← Polynomial.count_roots,Multiset.toFinset_sum_count_eq,
    (IsAlgClosed.splits p).natDegree_eq_card_roots]

lemma mult_le (p : ℂ[X]) (S : Finset ℂ) :
    ∑ a ∈ S, p.rootMultiplicity a ≤ p.natDegree := by
  rw [← mult_total]
  have h : ∑ a ∈ S, p.rootMultiplicity a =
      ∑ a ∈ S ∩ p.roots.toFinset, p.rootMultiplicity a := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro a ha he
    have h1 : a ∉ p.roots.toFinset := fun h => he (Finset.mem_inter.mpr ⟨ha,h⟩)
    simpa [← Polynomial.count_roots] using (Multiset.count_eq_zero.mpr
      (show a ∉ p.roots by simpa using h1))
  rw [h]
  exact Finset.sum_le_sum_of_subset Finset.inter_subset_right

lemma specialize {P : Place} {x : V} {k : ℤ} (hx : P.Ge k x) (hk : 0 < k)
    (p : ℂ[X]) : P.Ge k (aeval x p-cc (p.eval 0)) := by
  have h : X ∣ p-C (p.eval 0) := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero];simp
  obtain ⟨q,hq⟩ := h
  have h0 := lead_zero.mp (hx.lower hk)
  rw [← aeval_C x,← map_sub,hq,map_mul,aeval_X]
  simpa only [add_zero] using hx.mul (lead_zero.mpr (h0.aeval_at q)).ge

lemma specialize_vec {P : Place} {x u : V} {k : ℤ} (hx : P.Ge k x) (hk : 0 < k)
    (hu : P.Ge k u) {n : ℕ} (q : ℂ[X]) (p : Fin n → ℂ[X])
    (he : aeval x q * u = ∑ i, aeval x (p i) * P.s^i.val) :
    P.Ge k (aeval P.s (∑ i, C ((p i).eval 0)*X^i.val)) := by
  have h0 := lead_zero.mp (hx.lower hk)
  have ht := (lead_zero.mpr (h0.aeval_at q)).ge.mul hu
  rw [zero_add,he] at ht
  have ha : P.Ge k (∑ i : Fin n, (aeval x (p i)-cc ((p i).eval 0))*P.s^i.val) := by
    apply Ge.sum
    intro i _
    simpa only [add_zero] using (specialize hx hk (p i)).mul
      (lead_zero.mpr ((Germ.coord P).pow i.val)).ge
  simp only [sub_mul,Finset.sum_sub_distrib] at ha
  have hb := ht.sub ha
  rw [sub_sub_cancel] at hb
  simp only [map_sum,map_mul,aeval_C,map_pow,aeval_X,cc] at hb ⊢
  exact hb

lemma cannot_low {x s u : V} {n : ℕ} (hx : diff x ≠ 0)
    (hn : 0 < n) (ds : diff s ≠ 0)
    (S : Finset ℂ) (m : ℂ → ℕ) (hm : ∀ a ∈ S, 0 < m a)
    (hc : ∑ a ∈ S, m a=n)
    (hα : (Place.mk s (-1) ds).Exact 1 x)
    (hβ : ∀ a ∈ S, (Place.mk s a ds).Ge (m a) x)
    (hu : (Place.mk s (-1) ds).Exact 0 u)
    (hv : ∀ a ∈ S, (Place.mk s a ds).Ge (m a) u)
    (hl : u ∈ Low x s n) : False := by
  obtain ⟨q,p,_,he,hnz⟩ := low_expand hx hl
  let B : ℂ[X] := ∑ i : Fin n, C ((p i).eval 0)*X^i.val
  have hb : B=0 := by
    by_contra hh
    have hd : B.natDegree ≤ n-1 := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hle : ∑ a ∈ S, m a ≤ ∑ a ∈ S, B.rootMultiplicity a := by
      apply Finset.sum_le_sum
      intro a ha
      let P := Place.mk s a ds
      have h0 : P.Ge (m a) (aeval P.s B) := specialize_vec (hβ a ha)
        (by have := hm a ha;omega) (hv a ha) q p he
      have hr := P.ae_order hh
      by_contra! hlt
      exact hr.no_more h0 (by change (B.rootMultiplicity a:ℤ) < m a;omega)
    have h := mult_le B S
    omega
  have he0 (i : Fin n) : (p i).eval 0=0 := by
    have h := congrArg (fun Q : ℂ[X] => Q.coeff i.val) hb
    simp only [B,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,coeff_zero] at h
    exact h
  let T := Place.mk s (-1) ds
  have ht : T.Germ x 0 := lead_zero.mp (hα.ge.lower (by decide : (0:ℤ)<1))
  have hh := ((lead_zero.mpr (ht.aeval_at q)).exact_ (hnz he0)).mul hu
  rw [he,zero_add] at hh
  suffices T.Ge 1 (∑ i, aeval x (p i)*s^i.val) from
    hh.no_more this (by decide)
  apply Ge.sum
  intro i _
  have h := specialize hα.ge (by decide) (p i)
  rw [he0,map_zero,sub_zero] at h
  simpa only [add_zero] using h.mul (lead_zero.mpr ((Germ.coord T).pow i.val)).ge

#print axioms cannot_low
end LongJump.RF
