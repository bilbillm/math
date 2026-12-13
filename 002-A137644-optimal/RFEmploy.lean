import RFIsolate

/-! # Detecting the distinguished point by a logarithmic derivative -/
noncomputable section
namespace LongJump.RF
open Polynomial Place IntermediateField Module
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {x y s : V} {n : ℕ}

def Y : V := 1+t
lemma y_coord : Y=(pt (-1)).z := by simp [Y,add_comm]
lemma yn : Y ≠ 0 := by rw [y_coord];exact Place.zn _
lemma y_germ (a : ℂ) : (pt a).Germ Y (1+a) :=
  (Germ.one (pt a)).add (Germ.coord _)
lemma y_unit {a : ℂ} (ha : a ≠ -1) : (pt a).Exact 0 Y :=
  (lead_zero.mpr (y_germ _)).exact_ (by intro h;apply ha;linear_combination h)

lemma log_term {P : Place} {u : V} {k l : ℤ}
    (hy : P.Exact l y) (hl : l ≠ 0) (hu : P.Exact k u) :
    P.Germ (E y u/u) ((k:ℂ)/l) := by
  obtain ⟨_,hc,hy'⟩ := hy
  obtain ⟨b,hb,hu'⟩ := hu
  have h := (euler_lead hy' hc hl hu').div hu' hb
  rw [sub_self,show (k:ℂ)*b/l/b=(k:ℂ)/l by field_simp] at h
  exact lead_zero.mp h

lemma map_log (x : V) : E x Y/Y=x*mapF x := by
  rw [E_apply,Y,map_add,Derivation.map_one_eq_zero,dt,zero_add,mul_one,mapF]
  simp only [div_eq_mul_inv,mul_inv_rev];ring

lemma K_translate (x : V) (b : ℂ) : K (x-cc b)=K x := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr
      (sub_mem (mem_adjoin_simple_self ℂ x) ((K x).algebraMap_mem _))
  · apply adjoin_simple_le_iff.mpr
    have h := add_mem (mem_adjoin_simple_self ℂ (x-cc b)) ((K (x-cc b)).algebraMap_mem b)
    rwa [show algebraMap ℂ V b=cc b from rfl,sub_add_cancel] at h

lemma K_inverse (x : V) : K x⁻¹=K x := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self ℂ _))
  · exact adjoin_simple_le_iff.mpr (by simpa using inv_mem (mem_adjoin_simple_self ℂ x⁻¹))

lemma field_rank {P H : ℂ[X]} (hp : P ≠ 0) (hh : H ≠ 0)
    (hcop : IsCoprime P H) (hd : H.natDegree ≤ P.natDegree)
    (he : x=poly P/poly H) : finrank (K x) V=P.natDegree := by
  have h1 : x.num*H=P*x.denom := (RatFunc.num_mul_eq_mul_denom_iff hh).mpr he
  have h2 : P ∣ x.num := hcop.dvd_of_dvd_mul_right ⟨_,h1⟩
  have hn : x ≠ 0 := by rw [he];exact div_ne_zero (polyNZ hp) (polyNZ hh)
  have hl := natDegree_le_of_dvd h2 (RatFunc.num_ne_zero hn)
  have ha : x.num.natDegree ≤ P.natDegree := by
    rw [he];exact natDegree_le_of_dvd (RatFunc.num_div_dvd _ hh) hp
  have hb : x.denom.natDegree ≤ H.natDegree := by
    rw [he];exact natDegree_le_of_dvd (RatFunc.denom_div_dvd P H) hh
  rw [RatFunc.finrank_eq_max_natDegree]
  omega

theorem cyclic_log (hx : diff x ≠ 0) (hy : diff y ≠ 0) (he : K y=K x)
    (hE : ∃ c ∈ K x, ∀ v, E y v = c*E x v)
    (hs : Primitive s) (hd : finrank (K x) V=n+1) (hn : 0 < n)
    {ds : diff s ≠ 0} (hα : (Place.mk s (-1) ds).Exact 1 y)
    (hg : (Place.mk s (-1) ds).Exact 1 Y)
    (S : Finset ℂ) (m : ℂ → ℕ) (hm : ∀ a ∈ S, 0 < m a)
    (hc : ∑ a ∈ S, m a=n)
    (hβ : ∀ a ∈ S, (Place.mk s a ds).Exact (m a) y)
    (b : ℂ) (hb : 1 ≠ b)
    (hg' : ∀ a ∈ S, (Place.mk s a ds).Germ (E y Y/Y) b) :
    U x (mapF x) = ⊤ := by
  let v := E y Y/Y - cc b
  have hv : (Place.mk s (-1) ds).Exact 0 v := by
    have h : (Place.mk s (-1) ds).Germ (E y Y/Y) 1 := by
      simpa using log_term hα (by decide) hg
    exact (lead_zero.mpr (h.sub (Germ.const _ b))).exact_ (sub_ne_zero.mpr hb)
  have hw (a : ℂ) (ha : a ∈ S) : (Place.mk s a ds).Ge 1 v := by
    have hz := (hg' a ha).sub (Germ.const _ b)
    rw [sub_self] at hz
    exact (lead_zero.mpr hz).rise
  have ht : ∀ A : Space y, (∀ z ∈ A, E y z ∈ A) → v ∈ A → A=⊤ :=
    fun _ hst ha => separated_top hs hy (he.symm ▸ hd) hn hα S m hm hc hβ hst ha hv hw
  unfold Space at ht
  rw [he] at ht
  obtain ⟨c,hc,hE⟩ := hE
  apply ht
  · intro z hz
    rw [hE]
    exact kmul hc (U_stable hx _ _ hz)
  · unfold v
    rw [hE,mul_div_assoc,map_log]
    exact Submodule.sub_mem _
      (kmul hc (kmul (mem_adjoin_simple_self ℂ x) (U_iter x _ 0)))
      (kmem (U_one _ _) ((K x).algebraMap_mem b))

#print axioms cyclic_log
end LongJump.RF
