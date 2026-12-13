import RFEquation

/-! # A degree h relation bounds the differential span by h+1 -/
noncomputable section
namespace LongJump.RF
open Polynomial IntermediateField Module
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

abbrev K (x : V) := ℂ⟮x⟯
abbrev Space (x : V) := Submodule (K x) V
def U (x f : V) : Space x :=
  Submodule.span (K x) (insert 1 (Set.range (fun i : ℕ => (E x)^[i] f)))

variable {x f : V} {r h : ℕ}

lemma kmul {S : Space x} {a g : V} (ha : a ∈ K x) (hg : g ∈ S) : a*g ∈ S :=
  S.smul_mem (⟨a,ha⟩ : K x) hg

lemma kmem {S : Space x} (h1 : (1:V) ∈ S) {a : V} (ha : a ∈ K x) : a ∈ S := by
  simpa using kmul ha h1

lemma reg_in {g : V} (hg : g ∈ Reg x) : g ∈ K x := by
  obtain ⟨p,rfl⟩ := reg_iff.mp hg
  exact (mem_adjoin_simple_iff ℂ _).mpr ⟨p,1,by simp⟩

lemma stable (hx : diff x ≠ 0) {A : Set V}
    (h : ∀ g ∈ A, E x g ∈ Submodule.span (K x) A) :
    ∀ g ∈ Submodule.span (K x) A, E x g ∈ Submodule.span (K x) A := by
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add g z _ _ ig iz => rw [map_add]; exact Submodule.add_mem _ ig iz
  | smul a g hg ig =>
    rw [IntermediateField.smul_def,smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      mul_comm g]
    exact Submodule.add_mem _ (kmul a.property ig)
      (kmul (d_base (by rw [E_self hx];exact mem_adjoin_simple_self ℂ x) a.property) hg)

lemma U_one (x f : V) : (1:V) ∈ U x f :=
  Submodule.subset_span (Set.mem_insert _ _)

lemma U_iter (x f : V) (i : ℕ) : (E x)^[i] f ∈ U x f :=
  Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))

lemma U_stable (hx : diff x ≠ 0) (f : V) : ∀ g ∈ U x f, E x g ∈ U x f := by
  apply stable hx
  rintro _ (rfl | ⟨i,rfl⟩)
  · rw [Derivation.map_one_eq_zero];exact Submodule.zero_mem _
  · exact (Function.iterate_succ_apply' (E x) i f) ▸ U_iter x f (i+1)

def column (x f : V) (h : ℕ) : Option (Fin h) → V
  | none => 1
  | some i => (E x)^[i.val] f

abbrev base (x f : V) (h : ℕ) : Space x :=
  Submodule.span (K x) (Set.range (column x f h))

lemma b1 (x f : V) (h : ℕ) : (1:V) ∈ base x f h :=
  Submodule.subset_span (Set.mem_range_self none)

lemma bk (x f : V) {k h : ℕ} (hk : k < h) : (E x)^[k] f ∈ base x f h :=
  Submodule.subset_span (Set.mem_range_self (some (⟨k,hk⟩:Fin h)))

lemma close_base (hx : diff x ≠ 0) (he : (E x)^[h] f ∈ base x f h) :
    U x f ≤ base x f h := by
  have hle (i : ℕ) (hi : i ≤ h) : (E x)^[i] f ∈ base x f h := by
    rcases lt_or_eq_of_le hi with hi|rfl
    · exact bk _ _ hi
    exact he
  have hs : ∀ g ∈ base x f h, E x g ∈ base x f h := by
    apply stable hx
    rintro _ ⟨(_|i),rfl⟩
    · rw [column,Derivation.map_one_eq_zero];exact Submodule.zero_mem _
    · rw [column,← Function.iterate_succ_apply' (E x) i.val f]
      exact hle _ i.isLt
  refine Submodule.span_le.mpr ?_
  rintro _ (rfl | ⟨i,rfl⟩)
  · exact b1 _ _ _
  · change (E x)^[i] f ∈ base x f h
    induction i with
    | zero => exact hle 0 (Nat.zero_le _)
    | succ i ih => rw [Function.iterate_succ_apply']; exact hs _ ih

lemma poly_indep (hx : diff x ≠ 0) (b : ℕ → ℂ) {i : ℕ} (hi : i ≤ r) (hn : b i ≠ 0) :
    (∑ j ∈ Finset.range (r+1), x^j*cc (b j)) ≠ 0 := by
  intro he
  have hp : (∑ j ∈ Finset.range (r+1), C (b j)*X^j : ℂ[X]) = 0 := by
    apply (transcendental_iff.mp (transc hx))
    simpa only [map_sum,map_mul,map_pow,aeval_C,aeval_X,cc,mul_comm] using
      (show (aeval x) (∑ j ∈ Finset.range (r+1), C (b j)*X^j : ℂ[X]) =
        ∑ j ∈ Finset.range (r+1), x^j*cc (b j) from by
        simp only [map_sum,map_mul,map_pow,aeval_C,aeval_X,cc,mul_comm]).trans he
  have e := congrArg (fun p : ℂ[X] => p.coeff i) hp
  simp only [finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range,
    Nat.lt_succ_of_le hi,ite_true,coeff_zero] at e
  exact hn e

lemma close_equation (hx : diff x ≠ 0) {p : ℕ → ℂ[X]}
    (hd : ∀ j ≤ r, (p j).natDegree ≤ h) (i : ℕ)
    (hi : i ≤ r) (hi' : p i ≠ 0) (hi'' : (p i).natDegree=h)
    (he : (∑ j ∈ Finset.range (r+1), op x (p j) (x^j*f)) ∈ Reg x) :
    U x f ≤ base x f h := by
  let q := fun j => (p j).comp (X + C (j:ℂ))
  have hq (j : ℕ) : (q j).natDegree=(p j).natDegree := by
    dsimp [q]
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
  let b := fun j => (q j).coeff h
  have hb : b i ≠ 0 := by
    have hg : (q i).natDegree=h := (hq i).trans hi''
    change (q i).coeff h ≠ 0
    rw [← hg,coeff_natDegree,leadingCoeff_ne_zero]
    exact comp_X_add_C_ne_zero_iff.mpr hi'
  let c := ∑ j ∈ Finset.range (r+1), x^j*cc (b j)
  have hc : c ≠ 0 := poly_indep hx b hi hb
  have hK : c ∈ K x := reg_in (Submodule.sum_mem _
    (fun j _ => reg_mul (reg_pow x j) (reg_const x _)))
  let tail := fun j => ∑ k ∈ Finset.range h, x^j*(cc ((q j).coeff k) * (E x)^[k] f)
  have ht : (∑ j ∈ Finset.range (r+1), tail j) ∈ base x f h := by
    apply Submodule.sum_mem
    intro j _
    exact Submodule.sum_mem _ (fun k hk => kmul (reg_in (reg_pow x j))
      (kmul (reg_in (reg_const x _)) (bk x f (Finset.mem_range.mp hk))))
  have heq : (∑ j ∈ Finset.range (r+1), op x (p j) (x^j*f)) =
      (∑ j ∈ Finset.range (r+1), tail j) + c * (E x)^[h] f := by
    unfold c
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [op_move hx]
    have hqj : (q j).natDegree < h+1 := by
      rw [hq]; have := Finset.mem_range.mp hj; exact Nat.lt_succ_of_le (hd j (by omega))
    change x^j * op x (q j) f = _
    rw [op_range x f hqj,Finset.sum_range_succ,mul_add,Finset.mul_sum]
    simp only [tail,b,mul_assoc]
  rw [heq] at he
  have hc' := (Submodule.add_mem_iff_right _ ht).mp (kmem (b1 x f h) (reg_in he))
  apply close_base hx
  have t' := kmul (inv_mem hK) hc'
  rwa [← mul_assoc,inv_mul_cancel₀ hc,one_mul] at t'

theorem degree_of_cyclic (hx : diff x ≠ 0) (hu : U x f=⊤) (hr : Eqn x f r h) :
    finrank (K x) V ≤ h+1 := by
  classical
  obtain ⟨p,hp,hd,he⟩ := hr
  let S := (Finset.range (r+1)).filter (fun i => p i ≠ 0)
  have hr : r ∈ S := Finset.mem_filter.mpr ⟨by simp,hp⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image S (fun j => (p j).natDegree) ⟨r,hr⟩
  obtain ⟨hir,hi'⟩ := Finset.mem_filter.mp hi
  have hi0 : i ≤ r := by have := Finset.mem_range.mp hir;omega
  have dh (j : ℕ) (hj : j ≤ r) : (p j).natDegree ≤ (p i).natDegree := by
    by_cases hz : p j = 0
    · simp [hz]
    exact hmax j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hz⟩)
  have hl := close_equation hx dh i hi0 hi' rfl he
  rw [hu,top_le_iff] at hl
  have hh := finrank_range_le_card (R:=K x) (column x f (p i).natDegree)
  change finrank (K x) (base x f (p i).natDegree) ≤ _ at hh
  rw [hl,finrank_top,Fintype.card_option,Fintype.card_fin] at hh
  exact hh.trans (Nat.add_le_add_right (hd _ hi0) _)

#print axioms degree_of_cyclic
end LongJump.RF
