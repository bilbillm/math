import Width

/-! # Rationality of the Euler iterates, with a common denominator -/
noncomputable section
namespace LongJump
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 330000
set_option linter.unusedSimpArgs false

def Fraction (F : PS) : Prop :=
  ∃ (p q : Polynomial ℂ), q.eval 0 = 1 ∧ F*(q:PS)=(p:PS)

namespace Fraction
variable {F G : PS}

theorem poly (p : Polynomial ℂ) : Fraction (p:PS) := by
  exact ⟨p,1,by simp,by simp⟩

theorem one : Fraction 1 := by simpa using poly 1
theorem x : Fraction PowerSeries.X := by simpa using poly X

theorem mul (hF : Fraction F) (hG : Fraction G) : Fraction (F*G) := by
  obtain ⟨p,q,hq,hf⟩ := hF
  obtain ⟨a,b,hb,hg⟩ := hG
  refine ⟨p*a,q*b,by simp [hq,hb],?_⟩
  rw [coe_mul,coe_mul,← hf,← hg]
  ring

theorem sub (hF : Fraction F) (hG : Fraction G) : Fraction (F-G) := by
  obtain ⟨p,q,hq,hf⟩ := hF
  obtain ⟨a,b,hb,hg⟩ := hG
  refine ⟨p*b-a*q,q*b,by simp [hq,hb],?_⟩
  rw [coe_mul,coe_sub,coe_mul,coe_mul,← hf,← hg]
  ring

theorem inv (hF : Fraction F) (h0 : PowerSeries.constantCoeff F=1) :
    Fraction (F⁻¹) := by
  obtain ⟨p,q,hq,hf⟩ := hF
  have h := congrArg PowerSeries.constantCoeff hf
  simp only [map_mul,h0,constantCoeff_coe,coeff_zero_eq_eval_zero,hq,one_mul] at h
  refine ⟨q,p,h.symm,?_⟩
  rw [← hf,← mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [h0]),one_mul]

theorem deriv (hF : Fraction F) : Fraction (PowerSeries.derivative F) := by
  obtain ⟨p,q,hq,hf⟩ := hF
  have h := congrArg (fun f : PS => PowerSeries.derivative f) hf
  simp only [Derivation.leibniz,smul_eq_mul,PowerSeries.derivative_coe] at h
  refine ⟨derivative p*q-p*derivative q,q*q,by simp [hq],?_⟩
  rw [coe_mul,coe_sub,coe_mul,coe_mul]
  linear_combination (q:PS)*h - ((derivative q : Polynomial ℂ):PS)*hf

theorem delta_inv {u : PS} (hu : Fraction u) (hc : PowerSeries.constantCoeff u=1) :
    Fraction (delta u)⁻¹ :=
  (one.sub ((x.mul hu.deriv).mul (hu.inv hc))).inv (delta0 u)

theorem wU {D : Polynomial ℂ} (hD : D.eval 0 = 1) : Fraction (weightU D) := by
  have e := poly ((1 : Polynomial ℂ)+Polynomial.X)
  rw [coe_add,coe_one,coe_X] at e
  exact e.mul ((poly D).inv (Cert.ps_const hD))

theorem wF {D : Polynomial ℂ} (hD : D.eval 0 = 1) : Fraction (weightF D) :=
  ((poly D).inv (Cert.ps_const hD)).mul (delta_inv (wU hD) (weightU0 hD))

theorem iter {D : Polynomial ℂ} (hD : D.eval 0 = 1) (k : ℕ) :
    Fraction ((theta (weightU D))^[k] (weightF D)) := by
  induction k with
  | zero => exact wF hD
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (x.mul ih.deriv).mul (delta_inv (wU hD) (weightU0 hD))

theorem common {F : ℕ → PS} (hr : ∀ i, Fraction (F i)) (d : ℕ) :
    ∃ (M : Polynomial ℂ) (A : ℕ → Polynomial ℂ), M.eval 0=1 ∧
      ∀ k < d, F k * (M:PS) = (A k:PS) := by
  induction d with
  | zero => exact ⟨1,fun _ => 0,by simp,by simp⟩
  | succ d ih =>
    obtain ⟨M,A,hM,hA⟩ := ih
    obtain ⟨p,q,hq,hf⟩ := hr d
    refine ⟨M*q,fun i => if i=d then p*M else A i*q,by simp [hM,hq],?_⟩
    intro k hk
    by_cases e : k=d
    · subst k
      simp only [ite_true,coe_mul,← hf];ring
    · simp only [ite_eq_right e,coe_mul,← hA k (by omega)];ring

#print axioms iter
#print axioms common
end Fraction
end LongJump

