import RFWidth

/-! # Leading terms of rational functions at a finite place -/
noncomputable section
namespace LongJump.RF
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

structure Place where
  s : V
  a : ℂ
  ds : diff s ≠ 0

namespace Place
variable {P : Place} {u v : V} {b c : ℂ} {k l : ℤ}

def z (P : Place) : V := P.s - cc P.a

lemma zn (P : Place) : P.z ≠ 0 := by
  intro h
  have e := sub_eq_zero.mp h
  have d := congrArg diff e
  rw [Derivation.map_algebraMap] at d
  exact P.ds d

def D (P : Place) : Derivation ℂ V V := (diff P.s)⁻¹ • diff

lemma ds_one (P : Place) : P.D P.s=1 := inv_mul_cancel₀ P.ds
lemma dz (P : Place) : P.D P.z=1 := by
  rw [z,map_sub,Derivation.map_algebraMap,sub_zero,ds_one]

lemma ae_inj (P : Place) : Function.Injective (aeval P.s : ℂ[X] →ₐ[ℂ] V) :=
  transcendental_iff_injective.mp (transc P.ds)

lemma ae_ne (P : Place) {q : ℂ[X]} (hq : q.eval P.a ≠ 0) :
    aeval P.s q ≠ 0 := by
  intro e
  have h := transcendental_iff.mp (transc P.ds) q e
  exact hq (by simp [h])

def Germ (P : Place) (u : V) (b : ℂ) : Prop :=
  ∃ p q : ℂ[X], q.eval P.a ≠ 0 ∧ u * aeval P.s q = aeval P.s p ∧ p.eval P.a = b*q.eval P.a

namespace Germ

lemma ae (P : Place) (p : ℂ[X]) : P.Germ (aeval P.s p) (p.eval P.a) :=
  ⟨p,1,by simp,by simp,by simp⟩

lemma coord (P : Place) : P.Germ P.s P.a := by simpa using ae P X
lemma const (P : Place) (b : ℂ) : P.Germ (cc b) b := by simpa [cc] using ae P (C b)
lemma one (P : Place) : P.Germ 1 1 := by simpa using const P 1
lemma zero (P : Place) : P.Germ 0 0 := by simpa using const P 0

lemma eq (hu : P.Germ u b) (hv : P.Germ u c) : b=c := by
  obtain ⟨p,q,hq,e,hp⟩ := hu
  obtain ⟨a,d,hd,f,ha⟩ := hv
  have h : p*d=a*q := by
    apply P.ae_inj
    rw [map_mul,map_mul,← e,← f]
    ring
  have he := congrArg (eval P.a) h
  rw [eval_mul,eval_mul,hp,ha] at he
  apply mul_right_cancel₀ (mul_ne_zero hq hd)
  linear_combination he

lemma nz (hu : P.Germ u b) (hb : b ≠ 0) : u ≠ 0 := by
  intro h
  subst u
  exact hb (hu.eq (zero P))

lemma add (hu : P.Germ u b) (hv : P.Germ v c) : P.Germ (u+v) (b+c) := by
  obtain ⟨p,q,hq,e,hp⟩ := hu
  obtain ⟨a,d,hd,f,ha⟩ := hv
  refine ⟨p*d+a*q,q*d,by rw [eval_mul];exact mul_ne_zero hq hd,?_,?_⟩
  · rw [map_mul,map_add,map_mul,map_mul,← e,← f];ring
  · rw [eval_add,eval_mul,eval_mul,eval_mul,hp,ha];ring

lemma sub (hu : P.Germ u b) (hv : P.Germ v c) : P.Germ (u-v) (b-c) := by
  obtain ⟨p,q,hq,e,hp⟩ := hu
  obtain ⟨a,d,hd,f,ha⟩ := hv
  refine ⟨p*d-a*q,q*d,by rw [eval_mul];exact mul_ne_zero hq hd,?_,?_⟩
  · rw [map_mul,map_sub,map_mul,map_mul,← e,← f];ring
  · rw [eval_sub,eval_mul,eval_mul,eval_mul,hp,ha];ring

lemma mul (hu : P.Germ u b) (hv : P.Germ v c) : P.Germ (u*v) (b*c) := by
  obtain ⟨p,q,hq,e,hp⟩ := hu
  obtain ⟨a,d,hd,f,ha⟩ := hv
  refine ⟨p*a,q*d,by rw [eval_mul];exact mul_ne_zero hq hd,?_,?_⟩
  · rw [map_mul,map_mul,← e,← f];ring
  · rw [eval_mul,eval_mul,hp,ha];ring

lemma inv (hu : P.Germ u b) (hb : b ≠ 0) : P.Germ u⁻¹ b⁻¹ := by
  have hn := hu.nz hb
  obtain ⟨p,q,hq,e,hp⟩ := hu
  refine ⟨q,p,by rw [hp];exact mul_ne_zero hb hq,?_,?_⟩
  · rw [← e,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  · rw [hp,← mul_assoc,inv_mul_cancel₀ hb,one_mul]

lemma div (hu : P.Germ u b) (hv : P.Germ v c) (hc : c ≠ 0) : P.Germ (u/v) (b/c) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact hu.mul (hv.inv hc)

lemma pow (hu : P.Germ u b) (n : ℕ) : P.Germ (u^n) (b^n) := by
  induction n with
  | zero => simpa using one P
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul hu

lemma aeval_at (hu : P.Germ u b) (p : ℂ[X]) : P.Germ (aeval u p) (p.eval b) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,eval_add];exact hp.add hq
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,eval_mul,eval_C,eval_pow,eval_X]
    exact (const P a).mul (hu.pow i)

lemma at_z (P : Place) : P.Germ P.z 0 := by
  simpa [z] using (coord P).sub (const P P.a)

lemma shrink (hu : P.Germ u 0) : ∃ b, P.Germ (u/P.z) b := by
  obtain ⟨p,q,hq,e,hp⟩ := hu
  obtain ⟨a,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot P.a from by simpa using hp)
  rw [map_mul,map_sub,aeval_X,aeval_C] at e
  change u * aeval P.s q = P.z * aeval P.s a at e
  refine ⟨a.eval P.a/q.eval P.a,a,q,hq,?_,(div_mul_cancel₀ _ hq).symm⟩
  rw [div_mul_eq_mul_div,e,mul_div_cancel_left₀ _ P.zn]

lemma deriv (hu : P.Germ u b) : ∃ c, P.Germ (P.D u) c := by
  obtain ⟨p,q,hq,e,hp⟩ := hu
  have de := congrArg P.D e
  simp only [Derivation.leibniz,smul_eq_mul,Derivation.map_aeval,ds_one,mul_one] at de
  have h : P.D u =
      (aeval P.s (derivative p)*aeval P.s q-aeval P.s p*aeval P.s (derivative q)) /
      (aeval P.s q * aeval P.s q) := by
    apply (eq_div_iff (mul_ne_zero (P.ae_ne hq) (P.ae_ne hq))).mpr
    linear_combination aeval P.s q * de - aeval P.s (derivative q) * e
  rw [h]
  exact ⟨_,(((ae P _).mul (ae P _)).sub ((ae P _).mul (ae P _))).div
    ((ae P _).mul (ae P _)) (mul_ne_zero hq hq)⟩

end Germ

def Lead (P : Place) (k : ℤ) (u : V) (b : ℂ) : Prop := P.Germ (u/P.z^k) b
def Ge (P : Place) (k : ℤ) (u : V) : Prop := ∃ b, P.Lead k u b
def Exact (P : Place) (k : ℤ) (u : V) : Prop := ∃ b, b ≠ 0 ∧ P.Lead k u b

lemma lead_zero : P.Lead 0 u b ↔ P.Germ u b := by simp [Lead]
lemma lead_coord (P : Place) : P.Lead 1 P.z 1 := by
  rw [Lead,zpow_one,div_self P.zn]
  exact Germ.one _

namespace Lead
lemma ge (hu : P.Lead k u b) : P.Ge k u := ⟨_,hu⟩
lemma exact_ (hu : P.Lead k u b) (hb : b ≠ 0) : P.Exact k u := ⟨_,hb,hu⟩
lemma eq (hu : P.Lead k u b) (hv : P.Lead k u c) : b=c := Germ.eq hu hv
lemma add (hu : P.Lead k u b) (hv : P.Lead k v c) : P.Lead k (u+v) (b+c) := by
  rw [Lead,add_div];exact Germ.add hu hv
lemma sub (hu : P.Lead k u b) (hv : P.Lead k v c) : P.Lead k (u-v) (b-c) := by
  rw [Lead,sub_div];exact Germ.sub hu hv
lemma mul (hu : P.Lead k u b) (hv : P.Lead l v c) : P.Lead (k+l) (u*v) (b*c) := by
  rw [Lead,zpow_add₀ P.zn,← div_mul_div_comm]; exact Germ.mul hu hv
lemma div (hu : P.Lead k u b) (hv : P.Lead l v c) (hc : c ≠ 0) : P.Lead (k-l) (u/v) (b/c) := by
  rw [Lead,zpow_sub₀ P.zn,show (u/v)/(P.z^k/P.z^l) = u/P.z^k/(v/P.z^l) from by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv];ring]
  exact Germ.div hu hv hc
lemma lower (hu : P.Lead k u b) (h : l < k) : P.Lead l u 0 := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, k-l=(n:ℤ)+1 := ⟨(k-l-1).toNat,by omega⟩
  rw [Lead,show u/P.z^l = u/P.z^k * P.z^(k-l) from by
    rw [zpow_sub₀ P.zn];field_simp [P.zn],hn,← Nat.cast_succ,zpow_natCast]
  simpa using Germ.mul (show P.Germ _ b from hu) ((Germ.at_z P).pow (n+1))
lemma rise (hu : P.Lead k u 0) : P.Ge (k+1) u := by
  obtain ⟨d,hd⟩ := Germ.shrink hu
  exact ⟨d,by rw [Lead,zpow_add₀ P.zn,zpow_one,← div_div];exact hd⟩
end Lead

end Place
end LongJump.RF
