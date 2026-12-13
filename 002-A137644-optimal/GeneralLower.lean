import RFClass

/-! # Removing the ramification above zero, including repeated roots -/
noncomputable section
namespace LongJump.RF
open Polynomial Place Module
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {P Q : ℂ[X]} {x : V} {n r h : ℕ} {a : ℂ}

lemma mult_deriv (hp : P ≠ 0) (hd : derivative P ≠ 0) (ha : P.eval a=0) :
    (derivative P).rootMultiplicity a + 1=P.rootMultiplicity a := by
  have hh := (rootMultiplicity_pos hp).mpr (show P.IsRoot a from ha)
  have h := (poly_order a hp).deriv (by omega)
  rw [pt_D,dpoly] at h
  have he := h.eq (poly_order a hd)
  omega

lemma mult_crit (hp : P ≠ 0) (hp1 : P.eval (-1) ≠ 0) (hc : crit P ≠ 0)
    (ha : P.eval a=0) : (crit P).rootMultiplicity a + 1=P.rootMultiplicity a := by
  have hh := (rootMultiplicity_pos hp).mpr (show P.IsRoot a from ha)
  have he : a ≠ -1 := by intro e;subst a;contradiction
  have h := (poly_order a hp).deriv (by omega)
  rw [pt_D,dpoly] at h
  have hf := ((y_unit he).mul h).sub (poly_order a hp).ge (by omega)
  have hc' := poly_order a hc
  rw [crit,map_sub,map_mul,map_add,polyX,map_one,add_comm t,← show Y=1+t from rfl] at hc'
  have eq := hf.eq hc'
  unfold crit
  omega

def outside (P Q : ℂ[X]) : Finset ℂ := Q.roots.toFinset \ P.roots.toFinset

lemma outside_mem (hp : P ≠ 0) (ha : a ∈ outside P Q) :
    a ∈ Q.roots.toFinset ∧ P.eval a ≠ 0 := by
  obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp ha
  exact ⟨ha,fun e => hn (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr e))⟩

lemma count_outside (hp : P ≠ 0) (hq : Q ≠ 0)
    (hm : ∀ {a : ℂ}, P.eval a=0 → Q.rootMultiplicity a + 1=P.rootMultiplicity a) :
    (∑ a ∈ outside P Q, Q.rootMultiplicity a) + P.natDegree =
      Q.natDegree + P.roots.toFinset.card := by
  have hs : (∑ a ∈ P.roots.toFinset, Q.rootMultiplicity a) + P.roots.toFinset.card =
      P.natDegree := by
    rw [← mult_total P,← Finset.sum_congr (s₁:=P.roots.toFinset)
      (f:=fun a => Q.rootMultiplicity a + 1) rfl
      (show ∀ a ∈ P.roots.toFinset, Q.rootMultiplicity a + 1 = P.rootMultiplicity a from
        fun _ ha => hm ((mem_roots hp).mp (Multiset.mem_toFinset.mp ha)))]
    simp [Finset.sum_add_distrib]
  have hd : Disjoint (outside P Q) P.roots.toFinset :=
    Finset.disjoint_left.mpr fun a ha => (Finset.mem_sdiff.mp ha).2
  have ht : (∑ a ∈ outside P Q ∪ P.roots.toFinset, Q.rootMultiplicity a) = Q.natDegree := by
    rw [← mult_total Q]
    symm
    apply Finset.sum_subset
    · intro a ha
      by_cases hh : a ∈ P.roots.toFinset
      · exact Finset.mem_union_right _ hh
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,hh⟩)
    · exact fun _ _ hn => rootMultiplicity_eq_zero
        (fun e => hn (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr e)))
  rw [Finset.sum_union hd] at ht
  omega

theorem polynomial_general (he : x=poly P) (hx : diff x ≠ 0)
    (hd : P.natDegree=n+1)
    (hp : P.eval (-1) ≠ 0) (hp' : (derivative P).eval (-1) ≠ 0)
    (hr : Eqn x (mapF x) r h) : P.roots.toFinset.card ≤ r ∧ n ≤ h := by
  have df : finrank (K x) V=n+1 := by rw [he,field_rank_poly,hd]
  have hu : U x (mapF x)=⊤ := by
    by_cases hn : 0 < n
    · exact polynomial_cyclic he hx hd hn hp'
    have hs := (finrank_eq_one_iff_of_ne_zero (K:=K x) (1:V) one_ne_zero).mp
      (show finrank (K x) V=1 by omega)
    exact top_unique (hs ▸ (show Submodule.span (K x) {(1:V)} ≤ U x (mapF x) from
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (U_one _ _))))
  have dh := degree_of_cyclic hx hu hr
  have hq : derivative P ≠ 0 := by intro e;apply hx;rw [he,dpoly,e,map_zero]
  have hp0 : P ≠ 0 := by intro e;simp [e] at hd
  have hs (a : ℂ) (ha : a ∈ outside P (derivative P)) :
      Site x a ((derivative P).rootMultiplicity a) := by
    refine ⟨⟨_,(outside_mem hp0 ha).2,?_⟩,?_⟩
    · rw [he];exact poly_at _ _
    · rw [he,dpoly];exact poly_order _ hq
  have hh := (width_at_sites hx hu hr _ _ hs).2
  have h0 : (pt (-1)).Exact 0 (diff x) := by
    rw [he,dpoly]
    exact (lead_zero.mpr (poly_at _ _)).exact_ hp'
  have hg : Site x (-1) 0 :=
    ⟨⟨_,hp,by rw [he];exact poly_at _ _⟩,h0⟩
  have hnot : (-1:ℂ) ∉ outside P (derivative P) :=
    fun h => hp' ((mem_roots hq).mp (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp h).1))
  have ht := hh (-1) hnot hg (pole_mapF h0)
  have hc := count_outside hp0 hq (mult_deriv hp0 hq)
  rw [natDegree_derivative,hd] at hc
  omega

theorem pole_general (he : x=poly P/Y) (hx : diff x ≠ 0)
    (hd : P.natDegree=n+1) (hn : 0 < n)
    (hp : P.eval (-1) ≠ 0) (hr : Eqn x (mapF x) r h) :
    P.roots.toFinset.card ≤ r ∧ n ≤ h := by
  have hu := pole_cyclic he hx hd hn hp
  have dh := degree_of_cyclic hx hu hr
  have df := map_rank he hd hp
  have dv := degree_crit hd hn
  have hc : crit P ≠ 0 := by intro e;simp [e] at dv
  have hp0 : P ≠ 0 := by intro e;simp [e] at hd
  have hs (a : ℂ) (ha : a ∈ outside P (crit P)) : Site x a ((crit P).rootMultiplicity a) := by
    obtain ⟨hm,hpa⟩ := outside_mem hp0 ha
    have h0 : (crit P).eval a=0 := (mem_roots hc).mp (Multiset.mem_toFinset.mp hm)
    rw [eval_crit] at h0
    have hne : a ≠ -1 := by intro h;subst a;simp [hp] at h0
    have hn' : 1+a ≠ 0 := by intro h;apply hne;linear_combination h
    constructor
    · refine ⟨_,div_ne_zero hpa hn',?_⟩
      rw [he]
      exact (poly_at a P).div (y_germ a) hn'
    · rw [crit_d he]
      simpa only [mul_zero,sub_zero] using (poly_order a hc).div ((y_unit hne).pow 2)
  have hw := (width_at_sites hx hu hr _ _ hs).1
  have ht := count_outside hp0 hc (mult_crit hp0 hp hc)
  omega

#print axioms polynomial_general
#print axioms pole_general
end LongJump.RF
