import RFEmploy

/-! # The polynomial branch: an additional regular point gives a simple pole -/
noncomputable section
namespace LongJump.RF
open Polynomial Place IntermediateField Module
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {P : ℂ[X]} {x : V} {n r h : ℕ}

lemma simple_nonzero (h : P.Separable) {a : ℂ} (hp : P.eval a=0) :
    (derivative P).eval a ≠ 0 := by
  rw [Polynomial.Separable,Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ] at h
  simpa [hp] using h a

lemma field_rank_poly (P : ℂ[X]) : finrank (K (poly P)) V=P.natDegree := by
  rw [RatFunc.finrank_eq_max_natDegree]
  simp [poly]

lemma polynomial_cyclic (he : x=poly P) (hx : diff x ≠ 0)
    (hd : P.natDegree=n+1) (hn : 0 < n)
    (hp : (derivative P).eval (-1) ≠ 0) :
    U x (mapF x)=⊤ := by
  let b := P.eval (-1)
  let B := P-C b
  let y := x-cc b
  have hB : B.natDegree=n+1 := by rw [show B=P-C b from rfl,natDegree_sub_C,hd]
  have hb : B ≠ 0 := by intro h;simp [h] at hB
  have hy : y=poly B := by rw [show B=P-C b from rfl,map_sub,polyC,← he]
  have hy' : diff y=diff x := by rw [show y=x-cc b from rfl,map_sub,Derivation.map_algebraMap,sub_zero]
  have he' : ∃ c ∈ K x, ∀ v, E y v=c*E x v := by
    have hg : y ∈ K x := sub_mem (mem_adjoin_simple_self ℂ x) ((K x).algebraMap_mem b)
    have hx0 : x ≠ 0 := by intro ha;apply hx;rw [ha,map_zero]
    refine ⟨y/x,div_mem hg (mem_adjoin_simple_self ℂ x),fun v => ?_⟩
    rw [E_apply,E_apply,hy']
    field_simp
  have hd0 : finrank (K x) V=n+1 := by rw [he,field_rank_poly,hd]
  have h0 : (pt (-1)).Exact 0 (diff x) := by
    rw [he,dpoly]
    exact (lead_zero.mpr (poly_at _ _)).exact_ hp
  have hα : (pt (-1)).Exact 1 y :=
    shift_order (show (pt (-1)).Germ x b by rw [he];exact poly_at _ _) (m:=0) h0
  have hm1 : B.rootMultiplicity (-1)=1 := by
    rw [hy] at hα
    have eq := (poly_order (-1) hb).eq hα
    omega
  have hm2 : (-1:ℂ) ∈ B.roots.toFinset := by
    rw [Multiset.mem_toFinset,mem_roots hb,← rootMultiplicity_pos hb,hm1];decide
  let S := B.roots.toFinset.erase (-1)
  let m := fun a => B.rootMultiplicity a
  have hm (a : ℂ) (ha : a ∈ S) : 0 < m a :=
    (rootMultiplicity_pos hb).mpr ((mem_roots hb).mp (Multiset.mem_toFinset.mp
      (Finset.mem_erase.mp ha).2))
  have hc : ∑ a ∈ S, m a=n := by
    have ht := Finset.sum_erase_add _ m hm2
    change (∑ a ∈ S,m a) + B.rootMultiplicity (-1)=
      ∑ a ∈ B.roots.toFinset, B.rootMultiplicity a at ht
    rw [hm1,mult_total,hB] at ht
    exact Nat.add_right_cancel ht
  have hβ (a : ℂ) (_ : a ∈ S) : (pt a).Exact (m a) y := by rw [hy];exact poly_order _ hb
  apply cyclic_log hx (show diff y ≠ 0 by rwa [hy']) (K_translate x b) he'
    t_primitive hd0 hn (ds:=(pt (-1)).ds) hα
    (by rw [y_coord];exact Exact.coord (pt (-1))) S m hm hc hβ 0 one_ne_zero
  intro a ha
  have eq := log_term (hβ a ha) (by exact_mod_cast (hm a ha).ne')
    (y_unit (Finset.mem_erase.mp ha).1)
  simpa [pt] using eq

lemma pole_mapF (hx : (pt (-1)).Exact 0 (diff x)) : (pt (-1)).Exact (-1) (mapF x) := by
  have h : (pt (-1)).Exact 1 Y := by rw [y_coord];exact Exact.coord _
  simpa only [zero_sub,one_div,add_zero,Y,mapF] using (Exact.one _).div (h.mul hx)

theorem polynomial_lower (he : x=poly P) (hx : diff x ≠ 0)
    (hd : P.natDegree=n+1) (hn : 0 < n) (hsep : P.Separable)
    (hp : P.eval (-1) ≠ 0) (hp' : (derivative P).eval (-1) ≠ 0)
    (hr : Eqn x (mapF x) r h) : n+1 ≤ r ∧ n ≤ h := by
  have hu := polynomial_cyclic he hx hd hn hp'
  have dh := degree_of_cyclic hx hu hr
  have df : finrank (K x) V=n+1 := by rw [he,field_rank_poly,hd]
  have hq : derivative P ≠ 0 := by intro e;apply hx;rw [he,dpoly,e,map_zero]
  have hs (a : ℂ) (ha : a ∈ (derivative P).roots.toFinset) :
      Site x a ((derivative P).rootMultiplicity a) := by
    have hz : (derivative P).eval a=0 :=
      (mem_roots hq).mp (Multiset.mem_toFinset.mp ha)
    have hp0 : P.eval a ≠ 0 := fun h => simple_nonzero hsep h hz
    refine ⟨⟨_,hp0,?_⟩,?_⟩
    · rw [he];exact poly_at _ _
    · rw [he,dpoly];exact poly_order _ hq
  have hh := (width_at_sites hx hu hr _ _ hs).2
  have h0 : (pt (-1)).Exact 0 (diff x) := by
    rw [he,dpoly]
    exact (lead_zero.mpr (poly_at _ _)).exact_ hp'
  have hg : Site x (-1) 0 :=
    ⟨⟨_,hp,by rw [he];exact poly_at _ _⟩,h0⟩
  have hnot : (-1:ℂ) ∉ (derivative P).roots.toFinset :=
    fun h => hp' ((mem_roots hq).mp (Multiset.mem_toFinset.mp h))
  have ht := hh (-1) hnot hg (pole_mapF h0)
  rw [mult_total,natDegree_derivative,hd] at ht
  omega

#print axioms polynomial_cyclic
#print axioms polynomial_lower
end LongJump.RF
