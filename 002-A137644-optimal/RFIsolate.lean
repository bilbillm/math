import RFSeparate

/-!
# A differential subspace separating one simple point is the whole field

At the selected point the witness has order zero. On the rest of the
same fibre a succession of Euler factors raises its order without limit.
-/
noncomputable section
namespace LongJump.RF
open Polynomial Place IntermediateField Module
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
variable {P : Place} {x s f u : V} {k l : ℤ}

lemma preserve_step (hx : P.Exact l x) (hl : l ≠ 0)
    (hu : P.Ge k u) (c : ℂ) : P.Ge k (E x u - cc c*u) := by
  obtain ⟨_,hc,hx'⟩ := hx
  obtain ⟨_,hu'⟩ := hu
  exact (euler_lead hx' hc hl hu').ge.sub (hu'.ge.const_mul c)

lemma preserve_point (hx : P.Exact 1 x) (hu : P.Exact 0 u)
    {c : ℂ} (hc : c ≠ 0) : P.Exact 0 (E x u - cc c*u) := by
  obtain ⟨_,hb,hx'⟩ := hx
  obtain ⟨b,ha,hu'⟩ := hu
  have he : P.Lead 0 (cc c*u) (c*b) := by
    simpa only [zero_add] using (lead_zero.mpr (Germ.const P c)).mul hu'
  have h := (euler_lead hx' hb (by decide) hu').sub he
  exact h.exact_ (by simp [hc,ha])

lemma improve {A : Space x} (hst : ∀ y ∈ A, E x y ∈ A) {ds : diff s ≠ 0}
    (hα : (Place.mk s (-1) ds).Exact 1 x)
    (S : Finset ℂ) (m : ℂ → ℕ) (hm : ∀ a ∈ S, 0 < m a)
    (hβ : ∀ a ∈ S, (Place.mk s a ds).Exact (m a) x)
    (hk : 0 < k) (hu : u ∈ A) (ha : (Place.mk s (-1) ds).Exact 0 u)
    (hb : ∀ a ∈ S, (Place.mk s a ds).Ge k u) :
    ∃ v ∈ A, (Place.mk s (-1) ds).Exact 0 v ∧
      ∀ a ∈ S, (Place.mk s a ds).Ge (k+1) v := by
  classical
  suffices ∀ T : Finset ℂ, T ⊆ S →
      ∃ v ∈ A, (Place.mk s (-1) ds).Exact 0 v ∧
        (∀ a ∈ S, (Place.mk s a ds).Ge k v) ∧
        ∀ a ∈ T, (Place.mk s a ds).Ge (k+1) v by
    obtain ⟨v,hv,hv0,_,hv1⟩ := this S (by simp)
    exact ⟨v,hv,hv0,hv1⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ => ⟨u,hu,ha,hb,by simp⟩
  | insert a T hnot ih =>
    intro ht
    have has := ht (Finset.mem_insert_self a T)
    have hts : T ⊆ S := fun b h => ht (Finset.mem_insert_of_mem h)
    obtain ⟨v,hv,hv0,hv1,hv2⟩ := ih hts
    let c := (k:ℂ)/(m a:ℂ)
    have hc : c ≠ 0 := div_ne_zero (by exact_mod_cast hk.ne')
      (by exact_mod_cast (hm a has).ne')
    refine ⟨E x v-cc c*v,A.sub_mem (hst _ hv)
      (kmul (reg_in (reg_const x c)) hv),preserve_point hα hv0 hc,?_,?_⟩
    · intro b h
      exact preserve_step (hβ _ h) (by exact_mod_cast (hm _ h).ne') (hv1 b h) c
    intro b h
    rcases Finset.mem_insert.mp h with rfl|h
    · simpa only [Int.cast_natCast,c] using
        euler_step (hβ _ has) (by exact_mod_cast (hm _ has).ne') (hv1 _ has)
    · exact preserve_step (hβ _ (hts h)) (by exact_mod_cast (hm _ (hts h)).ne')
        (hv2 b h) c

lemma isolate {A : Space x} (hst : ∀ y ∈ A, E x y ∈ A) {ds : diff s ≠ 0}
    (hα : (Place.mk s (-1) ds).Exact 1 x)
    (S : Finset ℂ) (m : ℂ → ℕ) (hm : ∀ a ∈ S, 0 < m a)
    (hβ : ∀ a ∈ S, (Place.mk s a ds).Exact (m a) x)
    (hu : u ∈ A) (ha : (Place.mk s (-1) ds).Exact 0 u)
    (hb : ∀ a ∈ S, (Place.mk s a ds).Ge 1 u) (N : ℕ) :
    ∃ v ∈ A, (Place.mk s (-1) ds).Exact 0 v ∧
      ∀ a ∈ S, (Place.mk s a ds).Ge (N+1:ℤ) v := by
  induction N with
  | zero => simpa using (show ∃ v ∈ A, (Place.mk s (-1) ds).Exact 0 v ∧
      ∀ a ∈ S, (Place.mk s a ds).Ge 1 v from ⟨u,hu,ha,hb⟩)
  | succ n ih =>
    obtain ⟨v,hv,hv0,hv1⟩ := ih
    rw [Nat.cast_succ]
    exact improve hst hα S m hm hβ (by omega) hv hv0 hv1

theorem separated_top {n : ℕ} (hs : Primitive s) (hx : diff x ≠ 0)
    (hd : finrank (K x) V=n+1) (hn : 0 < n) {ds : diff s ≠ 0}
    (hα : (Place.mk s (-1) ds).Exact 1 x)
    (S : Finset ℂ) (m : ℂ → ℕ) (hm : ∀ a ∈ S, 0 < m a)
    (hc : ∑ a ∈ S, m a=n)
    (hβ : ∀ a ∈ S, (Place.mk s a ds).Exact (m a) x)
    {A : Space x} (hst : ∀ y ∈ A, E x y ∈ A)
    (hu : u ∈ A) (ha : (Place.mk s (-1) ds).Exact 0 u)
    (hb : ∀ a ∈ S, (Place.mk s a ds).Ge 1 u) : A=⊤ := by
  classical
  by_contra h
  obtain ⟨w,hw,he⟩ := low_multiplier hs hd h
  obtain ⟨j,hj⟩ := has_order (Place.mk s (-1) ds) hs hw
  let z := x^(-j)*w
  have hz : z ≠ 0 := mul_ne_zero (zpow_ne_zero _ hα.nz) hw
  have hz0 : (Place.mk s (-1) ds).Exact 0 z := by
    simpa only [z,mul_one,neg_add_cancel] using (hα.zpow (-j)).mul hj
  have hz1 (v : V) (hv : v ∈ A) : z*v ∈ Low x s n := by
    rw [show z*v=x^(-j)*(w*v) by unfold z;ring]
    exact kmul (zpow_mem (mem_adjoin_simple_self ℂ x) _) (he _ hv)
  have hgez (b : ℂ) : ∃ k, (Place.mk s b ds).Exact k z :=
    has_order _ hs hz
  choose k hk using hgez
  let N := S.sup fun b => ((m b:ℤ)-k b).toNat
  obtain ⟨v,hv,hv0,hv1⟩ := isolate hst hα S m hm hβ hu ha hb N
  refine cannot_low hx hn ds S m hm hc hα (fun a h => (hβ a h).ge) ?_ ?_ (hz1 _ hv)
  · simpa only [zero_add] using hz0.mul hv0
  · intro b hb
    have ht : ((m b:ℤ)-k b).toNat ≤ N :=
      Finset.le_sup (f:=fun b => ((m b:ℤ)-k b).toNat) hb
    exact ((hk b).ge.mul (hv1 b hb)).mono (by omega)

#print axioms separated_top
end LongJump.RF
