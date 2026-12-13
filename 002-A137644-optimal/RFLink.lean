import RFDiff

/-! # Rational functions regular at zero, viewed as formal power series -/
noncomputable section
namespace LongJump.RF
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def Link (F : PS) (g : V) : Prop :=
  ∃ p q : ℂ[X], q.eval 0 = 1 ∧ F*(q:PS) = (p:PS) ∧ g*poly q=poly p

namespace Link
variable {F G : PS} {f g : V}

theorem eq (h : Link F f) (k : Link F g) : f=g := by
  obtain ⟨p,q,hq,hf,he⟩ := h
  obtain ⟨a,b,hb,hg,hj⟩ := k
  have hs : p*b = a*q := by
    apply Polynomial.coe_injective
    rw [coe_mul,coe_mul,← hf,← hg]
    ring
  have hc := congrArg poly hs
  rw [map_mul,map_mul,← he,← hj] at hc
  have h1 : q ≠ 0 := by intro e; simp [e] at hq
  have h2 : b ≠ 0 := by intro e; simp [e] at hb
  apply mul_right_cancel₀ (mul_ne_zero (polyNZ h1) (polyNZ h2))
  linear_combination hc

theorem embed (p : ℂ[X]) : Link (p:PS) (poly p) :=
  ⟨p,1,by simp,by simp,by simp⟩

theorem one : Link 1 1 := by simpa using embed 1
theorem zero : Link 0 0 := by simpa using embed 0
theorem x : Link PowerSeries.X t := by simpa using embed X
theorem const (c : ℂ) : Link (PowerSeries.C c) (cc c) := by simpa using embed (C c)

theorem mul (h : Link F f) (k : Link G g) : Link (F*G) (f*g) := by
  obtain ⟨p,q,hq,he,hf⟩ := h
  obtain ⟨a,b,hb,hj,hg⟩ := k
  refine ⟨p*a,q*b,by simp [hq,hb],?_,?_⟩
  · rw [coe_mul,coe_mul,← he,← hj];ring
  · rw [map_mul,map_mul,← hf,← hg];ring

theorem pow (h : Link F f) (k : ℕ) : Link (F^k) (f^k) := by
  induction k with
  | zero => simpa using one
  | succ k ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem add (h : Link F f) (k : Link G g) : Link (F+G) (f+g) := by
  obtain ⟨p,q,hq,he,hf⟩ := h
  obtain ⟨a,b,hb,hj,hg⟩ := k
  refine ⟨p*b+a*q,q*b,by simp [hq,hb],?_,?_⟩
  · rw [coe_mul,coe_add,coe_mul,coe_mul,← he,← hj];ring
  · rw [map_mul,map_add,map_mul,map_mul,← hf,← hg];ring

theorem sub (h : Link F f) (k : Link G g) : Link (F-G) (f-g) := by
  obtain ⟨p,q,hq,he,hf⟩ := h
  obtain ⟨a,b,hb,hj,hg⟩ := k
  refine ⟨p*b-a*q,q*b,by simp [hq,hb],?_,?_⟩
  · rw [coe_mul,coe_sub,coe_mul,coe_mul,← he,← hj];ring
  · rw [map_mul,map_sub,map_mul,map_mul,← hf,← hg];ring

theorem inv (h : Link F f) (h0 : PowerSeries.constantCoeff F=1) :
    Link F⁻¹ f⁻¹ := by
  obtain ⟨p,q,hq,he,hf⟩ := h
  have hc := congrArg PowerSeries.constantCoeff he
  simp only [map_mul,h0,constantCoeff_coe,coeff_zero_eq_eval_zero,hq,one_mul] at hc
  have hp : p ≠ 0 := by intro e; simp [e] at hc
  have h1 : f ≠ 0 := by intro e; apply polyNZ hp;rw [← hf,e,zero_mul]
  refine ⟨q,p,hc.symm,?_,?_⟩
  · rw [← he,← mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [h0]),one_mul]
  · rw [← hf,← mul_assoc,inv_mul_cancel₀ h1,one_mul]

theorem nz (h : Link F f) (h0 : PowerSeries.constantCoeff F=1) : f ≠ 0 := by
  have ht := (h.inv h0).mul h
  rw [PowerSeries.inv_mul_cancel _ (by simp [h0])] at ht
  have e := ht.eq one
  intro hz
  simp [hz] at e

theorem deriv (h : Link F f) : Link (PowerSeries.derivative F) (diff f) := by
  obtain ⟨p,q,hq,he,hf⟩ := h
  have h1 := congrArg (fun f : PS => PowerSeries.derivative f) he
  simp only [Derivation.leibniz,smul_eq_mul,PowerSeries.derivative_coe] at h1
  have h2 := congrArg diff hf
  simp only [Derivation.leibniz,smul_eq_mul,dpoly] at h2
  refine ⟨derivative p*q-p*derivative q,q*q,by simp [hq],?_,?_⟩
  · rw [coe_mul,coe_sub,coe_mul,coe_mul]
    linear_combination (q:PS)*h1 - ((derivative q : Polynomial ℂ):PS)*he
  · rw [map_mul,map_sub,map_mul,map_mul]
    linear_combination poly q*h2 - poly (derivative q)*hf

theorem sum {ι : Type} {s : Finset ι} {A : ι → PS} {b : ι → V}
    (h : ∀ i, Link (A i) (b i)) : Link (∑ i ∈ s, A i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih
end Link

def mapR (D : ℂ[X]) : V := t*poly D/(1+t)
def mapF (x : V) : V := ((1+t)*diff x)⁻¹

theorem bridge {D : ℂ[X]} (hd : D.eval 0=1) :
    diff (mapR D) ≠ 0 ∧ Link (R (weightU D)) (mapR D) ∧
    Link (weightF D) (mapF (mapR D)) ∧
    ∀ {G : PS} {g : V}, Link G g →
      Link (theta (weightU D) G) (E (mapR D) g) := by
  let u : V := (1+t)*(poly D)⁻¹
  have h0 : PowerSeries.constantCoeff (D:PS)=1 := by
    rw [constantCoeff_coe,coeff_zero_eq_eval_zero,hd]
  have hu : Link (weightU D) u :=
    (Link.one.add Link.x).mul ((Link.embed D).inv h0)
  have hu0 := hu.nz (weightU0 hd)
  have hD := (Link.embed D).nz h0
  let v := 1-t*diff u*u⁻¹
  have hv : Link (delta (weightU D)) v :=
    Link.one.sub ((Link.x.mul hu.deriv).mul (hu.inv (weightU0 hd)))
  have hv0 := hv.nz (delta0 _)
  have hR : mapR D=t/u := by simp only [mapR,u,div_eq_mul_inv,mul_inv_rev,inv_inv];ring
  have hr : Link (R (weightU D)) (mapR D) := by
    rw [hR,div_eq_mul_inv]
    exact Link.x.mul (hu.inv (weightU0 hd))
  have dx : diff (mapR D) = v/u := by
    rw [hR,Derivation.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,dt]
    unfold v
    field_simp
  refine ⟨by rw [dx];exact div_ne_zero hv0 hu0,hr,?_,?_⟩
  · have e : mapF (mapR D) = (poly D)⁻¹*v⁻¹ := by
      have h : 1+t=u*poly D := by simp only [u,mul_assoc,inv_mul_cancel₀ hD,mul_one]
      rw [mapF,dx,h,show u*poly D*(v/u)=v*poly D by field_simp]
      simp [mul_comm]
    rw [e]
    exact ((Link.embed D).inv h0).mul (hv.inv (delta0 _))
  · intro G g hg
    rw [E_apply,dx,hR,show t/u/(v/u)*diff g=t*diff g*v⁻¹ by field_simp]
    exact (Link.x.mul hg.deriv).mul (hv.inv (delta0 _))

#print axioms bridge
end LongJump.RF
