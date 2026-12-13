import RFLocal

/-! # Orders, derivation, and the local Euler step -/
noncomputable section
namespace LongJump.RF.Place
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
variable {P : Place} {u v x : V} {b c : ℂ} {k l : ℤ}

lemma Lead.deriv (hu : P.Lead k u b) : P.Lead (k-1) (P.D u) (k*b) := by
  let y := u/P.z^k
  have hg : P.Germ y b := hu
  have hy : y*P.z^k=u := div_mul_cancel₀ u (zpow_ne_zero _ P.zn)
  obtain ⟨a,ha⟩ := hg.deriv
  have h : P.D u / P.z^(k-1) = P.z*P.D y + cc (k:ℂ)*y := by
    have e := congrArg P.D hy
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_zpow,smul_eq_mul,
      zsmul_eq_mul,P.dz,mul_one] at e
    rw [← e,map_intCast]
    have he : P.z ^ k=P.z^(k-1)*P.z := by
      rw [← zpow_add_one₀ P.zn,sub_add_cancel]
    rw [he]
    field_simp [P.zn]
    ring
  rw [Lead,h]
  simpa using ((Germ.at_z P).mul ha).add ((Germ.const P (k:ℂ)).mul hg)

lemma E_local (P : Place) (x u : V) : E x u = x / P.D x * P.D u := by
  rw [E_apply]
  change x/diff x * diff u = x / ((diff P.s)⁻¹*diff x) * ((diff P.s)⁻¹*diff u)
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  have h := P.ds
  field_simp



namespace Ge
lemma mono (h : P.Ge k u) (hl : l ≤ k) : P.Ge l u := by
  rcases lt_or_eq_of_le hl with h'|rfl
  · obtain ⟨c,hc⟩ := h;exact (hc.lower h').ge
  exact h
lemma lower (h : P.Ge k u) (hl : l < k) : P.Lead l u 0 := by
  obtain ⟨c,hc⟩ := h;exact hc.lower hl
lemma zero (P : Place) (k : ℤ) : P.Ge k 0 := by
  exact ⟨0,by simp only [Lead,zero_div];exact Germ.zero _⟩
lemma add (hu : P.Ge k u) (hv : P.Ge k v) : P.Ge k (u+v) := by
  obtain ⟨_,h1⟩ := hu;obtain ⟨_,h2⟩ := hv;exact (h1.add h2).ge
lemma sub (hu : P.Ge k u) (hv : P.Ge k v) : P.Ge k (u-v) := by
  obtain ⟨_,h1⟩ := hu;obtain ⟨_,h2⟩ := hv;exact (h1.sub h2).ge
lemma sum {ι : Type} {s : Finset ι} {f : ι → V} (h : ∀ i ∈ s, P.Ge k (f i)) :
    P.Ge k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _ _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
lemma mul (hu : P.Ge k u) (hv : P.Ge l v) : P.Ge (k+l) (u*v) := by
  obtain ⟨_,h1⟩ := hu;obtain ⟨_,h2⟩ := hv;exact (h1.mul h2).ge
lemma const_mul (hu : P.Ge k u) (c : ℂ) : P.Ge k (cc c*u) := by
  simpa using (lead_zero.mpr (Germ.const P c)).ge.mul hu
lemma deriv (hu : P.Ge k u) : P.Ge (k-1) (P.D u) := by
  obtain ⟨_,h⟩ := hu;exact h.deriv.ge
lemma deriv_zero (hu : P.Ge 0 u) : P.Ge 0 (P.D u) := by
  obtain ⟨c,h⟩ := hu;obtain ⟨b,hb⟩ := (lead_zero.mp h).deriv;exact (lead_zero.mpr hb).ge
end Ge

namespace Exact
lemma ge (hu : P.Exact k u) : P.Ge k u := by obtain ⟨_,_,h⟩ := hu; exact h.ge
lemma nz (hu : P.Exact k u) : u ≠ 0 := by
  obtain ⟨b,hb,h⟩ := hu
  intro e
  subst u
  simp only [Lead,zero_div] at h
  exact hb (h.eq (Germ.zero _))
lemma no_more (hu : P.Exact k u) (h : P.Ge l u) (hl : k < l) : False := by
  obtain ⟨b,hb,he⟩ := hu
  exact hb (he.eq (h.lower hl))
lemma eq (hu : P.Exact k u) (hv : P.Exact l u) : k=l := by
  rcases lt_trichotomy k l with h|h|h
  · exact False.elim (hu.no_more hv.ge h)
  · exact h
  exact False.elim (hv.no_more hu.ge h)
lemma add (hu : P.Exact k u) (hv : P.Ge l v) (h : k < l) : P.Exact k (u+v) := by
  obtain ⟨b,hb,he⟩ := hu
  exact (he.add (hv.lower h)).exact_ (by simpa)
lemma sub (hu : P.Exact k u) (hv : P.Ge l v) (h : k < l) : P.Exact k (u-v) := by
  obtain ⟨b,hb,he⟩ := hu
  exact (he.sub (hv.lower h)).exact_ (by simpa)
lemma mul (hu : P.Exact k u) (hv : P.Exact l v) : P.Exact (k+l) (u*v) := by
  obtain ⟨_,hb,hb'⟩ := hu; obtain ⟨_,hc,hc'⟩ := hv
  exact (hb'.mul hc').exact_ (mul_ne_zero hb hc)
lemma div (hu : P.Exact k u) (hv : P.Exact l v) : P.Exact (k-l) (u/v) := by
  obtain ⟨_,hb,hb'⟩ := hu; obtain ⟨_,hc,hc'⟩ := hv
  exact (hb'.div hc' hc).exact_ (div_ne_zero hb hc)
lemma one (P : Place) : P.Exact 0 1 := (lead_zero.mpr (Germ.one _)).exact_ one_ne_zero
lemma coord (P : Place) : P.Exact 1 P.z := (lead_coord P).exact_ one_ne_zero
lemma const (P : Place) (hc : c ≠ 0) : P.Exact 0 (cc c) :=
  (lead_zero.mpr (Germ.const P _)).exact_ hc
lemma pow (hu : P.Exact k u) (n : ℕ) : P.Exact (n*k) (u^n) := by
  induction n with
  | zero => simpa using one P
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hu
lemma zpow (hu : P.Exact k u) (n : ℤ) : P.Exact (n*k) (u^n) := by
  cases n with
  | ofNat n => exact_mod_cast hu.pow n
  | negSucc n =>
    have h := (one P).div (hu.pow (n+1))
    rw [zpow_negSucc]
    simpa only [one_div,zero_sub,Int.negSucc_eq,neg_mul,Nat.cast_succ] using h
lemma deriv (hu : P.Exact k u) (hne : k ≠ 0) : P.Exact (k-1) (P.D u) := by
  obtain ⟨_,hb,h⟩ := hu
  exact h.deriv.exact_ (mul_ne_zero (by exact_mod_cast hne) hb)
lemma const_mul (hu : P.Exact k u) (hc : c ≠ 0) : P.Exact k (cc c*u) := by
  simpa using (const P hc).mul hu
end Exact

lemma ae_order (P : Place) {p : ℂ[X]} (hp : p ≠ 0) :
    P.Exact ((p.rootMultiplicity P.a:ℕ):ℤ) (aeval P.s p) := by
  obtain ⟨q,he,hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp P.a
  have hn : q.eval P.a ≠ 0 := fun h => hq (dvd_iff_isRoot.mpr h)
  have h := ((Exact.coord P).pow (p.rootMultiplicity P.a)).mul ((Germ.ae P q |> lead_zero.mpr).exact_ hn)
  rw [mul_one,add_zero] at h
  conv => arg 3; rw [he,map_mul,map_pow,map_sub,aeval_X,aeval_C]
  exact h

lemma pull_order {e : ℕ} (hx : P.Germ x b) (ho : P.Exact (e:ℤ) (x-cc b))
    {p : ℂ[X]} (hp : p ≠ 0) :
    P.Exact ((p.rootMultiplicity b:ℤ)*e) (aeval x p) := by
  obtain ⟨q,he,hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp b
  have hn : q.eval b ≠ 0 := fun h => hq (dvd_iff_isRoot.mpr h)
  have h := (ho.pow (p.rootMultiplicity b)).mul ((lead_zero.mpr (hx.aeval_at q)).exact_ hn)
  rw [add_zero] at h
  conv => arg 3; rw [he,map_mul,map_pow,map_sub,aeval_X,aeval_C]
  exact h

lemma euler_lead (hx : P.Lead l x c) (hc : c ≠ 0) (hl : l ≠ 0) (hu : P.Lead k u b) :
    P.Lead k (E x u) ((k:ℂ)*b/l) := by
  have hl' : (l:ℂ) ≠ 0 := by exact_mod_cast hl
  have h := (hx.div hx.deriv (mul_ne_zero hl' hc)).mul hu.deriv
  rw [show l-(l-1)+(k-1)=k by omega,
    show c/((l:ℂ)*c)*((k:ℂ)*b)=(k:ℂ)*b/l by field_simp] at h
  rw [P.E_local]
  exact h

lemma euler_step (hx : P.Exact l x) (hl : l ≠ 0) (hu : P.Ge k u) :
    P.Ge (k+1) (E x u-cc ((k:ℂ)/l)*u) := by
  obtain ⟨_,hc,hx'⟩ := hx
  obtain ⟨a,ha⟩ := hu
  have h := (euler_lead hx' hc hl ha).sub (by
    simpa using (lead_zero.mpr (Germ.const P ((k:ℂ)/l))).mul ha :
    P.Lead k (cc ((k:ℂ)/l)*u) (((k:ℂ)/l)*a))
  rw [show (k:ℂ)*a/l-((k:ℂ)/l)*a=0 by ring] at h
  exact h.rise

#print axioms euler_step
end LongJump.RF.Place
