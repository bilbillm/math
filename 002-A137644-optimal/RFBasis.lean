import RFWitness

/-!
# One coordinate detects a proper differential span

Any proper K-subspace can be multiplied by a nonzero rational function
so that it lies in the span of 1,s,...,s^(d-2). We also clear denominators
primitively at the chosen base value.
-/
noncomputable section
namespace LongJump.RF
open Polynomial IntermediateField Module
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

abbrev Low (x s : V) (n : ℕ) : Space x :=
  Submodule.span (K x) (Set.range (fun i : Fin n => s^i.val))

variable {x s : V} {n : ℕ}

lemma primitive_degree (hs : Primitive s) (hd : finrank (K x) V=n+1) :
    (minpoly (K x) s).natDegree=n+1 := by
  have hn : Module.Finite (K x) V := Module.finite_of_finrank_pos (by omega)
  have hij : (K x)⟮s⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K:=ℂ),
      IntermediateField.restrictScalars_adjoin]
    exact top_unique ((show ℂ⟮s⟯=⊤ from hs) ▸
      IntermediateField.adjoin.mono ℂ {s} ((K x:Set V) ∪ {s}) Set.subset_union_right)
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral s),hij,
    IntermediateField.finrank_top',hd]

lemma low_rank (hs : Primitive s) (hd : finrank (K x) V=n+1) :
    finrank (K x) (Low x s n) = n := by
  have e := primitive_degree hs hd
  let f := fun i : Fin n => (⟨i.val,by rw [e];omega⟩ : Fin (minpoly (K x) s).natDegree)
  have hi : Function.Injective f := fun _ _ h => Fin.ext (congrArg (fun j : Fin (minpoly (K x) s).natDegree => j.val) h)
  have hl : LinearIndependent (K x) (fun i : Fin n => s^i.val) :=
    (linearIndependent_pow (K:=K x) s).comp f hi
  exact (finrank_span_eq_card hl).trans (Fintype.card_fin _)

lemma low_multiplier (hs : Primitive s) (hd : finrank (K x) V=n+1)
    {A : Space x} (ha : A ≠ ⊤) :
    ∃ w : V, w ≠ 0 ∧ ∀ u ∈ A, w*u ∈ Low x s n := by
  have hn : Module.Finite (K x) V := Module.finite_of_finrank_pos (by omega)
  let M := Low x s n
  let L : V →ₗ[K x] (A →ₗ[K x] (V ⧸ M)) :=
    { toFun := fun w => M.mkQ.comp ((LinearMap.mul (K x) V w).comp A.subtype)
      map_add' := by
        intro u v
        ext a
        change M.mkQ ((u+v)*a.val) = M.mkQ (u*a.val) + M.mkQ (v*a.val)
        rw [add_mul,map_add]
      map_smul' := by
        intro c u
        ext a
        change M.mkQ ((c • u)*a.val) = c • M.mkQ (u*a.val)
        rw [smul_mul_assoc,map_smul] }
  have hq : finrank (K x) (V ⧸ M) = 1 := by
    have he := M.finrank_quotient_add_finrank
    have ht : finrank (K x) M = n := low_rank hs hd
    omega
  have hlt : finrank (K x) (A →ₗ[K x] (V ⧸ M)) < finrank (K x) V := by
    rw [finrank_linearMap,hq,mul_one]
    exact Submodule.finrank_lt ha
  have hw' : ∃ w, w ∈ LinearMap.ker L ∧ w ≠ 0 := by
    by_contra! hr
    apply LinearMap.ker_ne_bot_of_finrank_lt (f:=L) hlt
    exact bot_unique (fun w hw => (show w=0 from hr w hw))
  obtain ⟨w,hw,hn⟩ := hw'
  refine ⟨w,hn,fun u hu => ?_⟩
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hw) (⟨u,hu⟩ : A)
  rw [← Submodule.ker_mkQ (Low x s n)]
  exact LinearMap.mem_ker.mpr h

variable {ι : Type} [Fintype ι]

def Common (c : ι → K x) (q : ℂ[X]) : Prop :=
  q ≠ 0 ∧ ∃ p : ι → ℂ[X], ∀ i, aeval x q * (c i).val=aeval x (p i)

lemma exists_common (c : ι → K x) : ∃ q, Common c q := by
  classical
  have h (i : ι) : ∃ q : ℂ[X], q ≠ 0 ∧ ∃ p : ℂ[X], aeval x q * (c i).val=aeval x p := by
    obtain ⟨p,q,hq⟩ := (mem_adjoin_simple_iff ℂ _).mp (c i).property
    by_cases h : aeval x q = 0
    · exact ⟨1,one_ne_zero,0,by simp [hq,h]⟩
    · have hn : q ≠ 0 := by intro e;apply h;rw [e,map_zero]
      exact ⟨q,hn,p,by rw [hq,mul_div_cancel₀ _ h]⟩
  choose q hq p hp using h
  let b := ∏ i, q i
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hq i)
  have he (i : ι) : ∃ u : ℂ[X], aeval x b * (c i).val = aeval x u := by
    obtain ⟨w,hw⟩ := Finset.dvd_prod_of_mem q (Finset.mem_univ i)
    refine ⟨w*p i,?_⟩
    unfold b
    rw [hw,map_mul,map_mul,← hp]
    ring
  choose a ha using he
  exact ⟨b,hb,a,ha⟩

lemma primitive_common (hx : diff x ≠ 0) (c : ι → K x) :
    ∃ (q : ℂ[X]) (p : ι → ℂ[X]), q ≠ 0 ∧
      (∀ i, aeval x q * (c i).val=aeval x (p i)) ∧
      ((∀ i, (p i).eval 0=0) → q.eval 0 ≠ 0) := by
  classical
  obtain ⟨b,hb⟩ := exists_common c
  have hx0 : x ≠ 0 := by intro h;apply hx;rw [h,map_zero]
  let T := fun k : ℕ => ∃ q, Common c q ∧ q.natDegree=k
  have hn : ∃ k, T k := ⟨b.natDegree,b,hb,rfl⟩
  obtain ⟨q,⟨hq,p,hp⟩,hd⟩ := Nat.find_spec hn
  refine ⟨q,p,hq,hp,?_⟩
  intro h he
  obtain ⟨w,hw⟩ := (show X ∣ q from X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,he]))
  have het (i : ι) : ∃ z, p i=X*z := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,h])
  choose z hz using het
  have hw' : w ≠ 0 := by intro h';simp [hw,h'] at hq
  have hc : Common c w := by
    refine ⟨hw',z,fun i => ?_⟩
    have e := hp i
    rw [hw,hz,map_mul,map_mul,aeval_X,mul_assoc] at e
    exact mul_left_cancel₀ hx0 e
  have hm := Nat.find_min' hn (show T w.natDegree from ⟨w,hc,rfl⟩)
  rw [hw,natDegree_mul X_ne_zero hw',natDegree_X] at hd
  omega

theorem low_expand (hx : diff x ≠ 0) {u : V} (hu : u ∈ Low x s n) :
    ∃ (q : ℂ[X]) (p : Fin n → ℂ[X]), q ≠ 0 ∧
      aeval x q * u = ∑ i, aeval x (p i)*s^i.val ∧
      ((∀ i, (p i).eval 0=0) → q.eval 0 ≠ 0) := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (K x)).mp hu
  obtain ⟨q,p,hq,hp,hn⟩ := primitive_common hx c
  refine ⟨q,p,hq,?_,hn⟩
  rw [← hc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [IntermediateField.smul_def,smul_eq_mul,← mul_assoc,hp]

#print axioms low_multiplier
#print axioms low_expand
end LongJump.RF
