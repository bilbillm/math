import GeneralUpper

/-! # Transporting the corrected certificate through the formal transform -/
noncomputable section
namespace LongJump.Cert
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option linter.unusedSimpArgs false

section
open PowerSeries
variable {D P H G A B V Z u : PS}

lemma red_identity (hu : constantCoeff u=1)
    (hd : constantCoeff D=1) (hh : constantCoeff H=1) (hg : constantCoeff G ≠ 0)
    (hD : u*D=1+X) (hP : R u * H=P)
    (hA : D*H=A*G) (hB : D*H + X*derivative D*H - P=B*G)
    (hV : X*derivative H*D=V*G)
    (hZ : X*derivative G*A=Z*G) (r n k : ℕ) :
    trf u (scale u D H r * (X^k * ((k:PS)*A - ((n:PS)+(r:PS))*B +
        (1-(r:PS))*V - Z))) (n+r)=0 := by
  let b := auxG H r k * G⁻¹
  have gn : G ≠ 0 := by intro hz;apply hg;rw [hz,map_zero]
  have hb : b*G=auxG H r k := by
    rw [show b=auxG H r k * G⁻¹ from rfl,mul_assoc,PowerSeries.inv_mul_cancel _ hg,mul_one]
  have hi : D⁻¹*A=H*G⁻¹ := by
    apply mul_right_cancel₀ gn
    rw [mul_assoc,mul_assoc H,← hA,← mul_assoc,PowerSeries.inv_mul_cancel _ hg,
      PowerSeries.inv_mul_cancel D (by rw [hd];norm_num),mul_one,one_mul]
  have hc : scale u D H r * (X^k*Z)*G = theta u G * b := by
    rw [mul_assoc,mul_assoc,← hZ]
    unfold scale theta
    dsimp [b,auxG]
    linear_combination X^k*X*derivative G*(delta u)⁻¹*(H^r)⁻¹*hi
  have ht : theta u (auxG H r k) = theta u b * G + theta u G * b := by
    rw [← hb,theta,theta,theta,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring
  rw [transportJ hu hD hP] at hB
  have h0 := zero_column_identity hd hh u r n k
  rw [ht] at h0
  have eq : scale u D H r * (X^k * ((k:PS)*A - ((n:PS)+(r:PS))*B +
        (1-(r:PS))*V - Z)) = theta u b - ((n:PS)+(r:PS))*b := by
    apply mul_right_cancel₀ gn
    rw [hB,hV,hA,← hb] at h0
    linear_combination h0 - hc
  rw [eq,trf_sub,trf_theta hu]
  have e : (n:PS)+(r:PS)=C ((n:ℂ)+(r:ℂ)) := by rw [map_add,map_natCast,map_natCast]
  rw [e,trf_C_mul,Nat.cast_add,sub_self]
end

open Polynomial
variable {D P H : N} {r d : ℕ}

lemma val_red (U : Reduction D P H r) (hd : D.eval 0=1) (hh : H.eval 0=1)
    (hr : X*D*H=P*(X+1)) (n k : ℕ) :
    valAt D H r n (X^k * redLow U k) = 0 := by
  simp only [valAt,redLow,map_mul,map_pow,specX,map_sub,map_add,specC,specLift,
    eval_natCast,eval_add,eval_X,eval_sub,eval_one,map_natCast,map_one]
  have hG : PowerSeries.constantCoeff (U.G:PS) ≠ 0 := by
    rw [constantCoeff_coe,coeff_zero_eq_eval_zero]
    exact U.nz
  apply red_identity (weightU0 hd) (ps_const hd) (ps_const hh) hG
    (identityU hd) (identityR hd hr)
  · simpa only [coe_mul] using congrArg (fun p : N => (p:PS)) U.first
  · simpa only [J,coe_mul,coe_sub,coe_add,coe_X,PowerSeries.derivative_coe] using
      congrArg (fun p : N => (p:PS)) U.middle
  · simpa only [W,coe_mul,coe_X,PowerSeries.derivative_coe] using
      congrArg (fun p : N => (p:PS)) U.last
  · simpa only [coe_mul,coe_X,PowerSeries.derivative_coe] using
      congrArg (fun p : N => (p:PS)) U.correction

lemma red_exacts (U : Reduction D P H r)
    (hd : D.eval 0=1) (hp : P.eval 0=0) (hh : H.eval 0=1)
    (hr : X*D*H=P*(X+1)) (hP : P.natDegree ≤ d) (hH : H.natDegree ≤ d)
    (hd' : 0 < d) :
    ∃ a : Fin (r+1) → N, (∃ i, a i ≠ 0) ∧ ∀ n : ℕ,
      ∑ i, (a i).eval (n:ℂ)*weighted D (n+i.val) = 0 := by
  obtain ⟨a,b,ha,h⟩ := redKernel U hd hp hh hP hH hd'
  refine ⟨a,ha,?_⟩
  intro n
  have hev := congrArg (valAt D H r n) h
  have vadd (s t : T) : valAt D H r n (s+t) = valAt D H r n s + valAt D H r n t := by
    simp only [valAt,map_add,mul_add,trf,add_mul]
  have vz : valAt D H r n 0 = 0 := by simp [valAt,trf]
  have v (i : Fin (r+1)) := val_step hd hh hr r n i (by omega)
  simp only [vadd,valSum,valC,v,val_red U hd hh hr,mul_zero,Finset.sum_const_zero,add_zero,vz] at hev
  exact hev

#print axioms red_exacts
end LongJump.Cert
