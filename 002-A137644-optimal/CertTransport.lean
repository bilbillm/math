import Certificate
import Transport

/-!
# A uniform polynomial certificate gives an all-index recurrence
The polynomial indeterminate in the coefficient ring is specialized to
each natural n only after obtaining a single symbolic kernel vector.
-/
noncomputable section
namespace LongJump.Cert
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false

def spec (n : ℕ) : T →+* PS :=
  coeToPowerSeries.ringHom.comp (mapRingHom (evalRingHom (n:ℂ)))

@[simp] theorem specC (n : ℕ) (p : N) :
    spec n (C p) = PowerSeries.C (p.eval (n:ℂ)) := by
  change (((C p).map (evalRingHom (n:ℂ))) : PS) = _
  rw [map_C,coe_C]
  rfl

@[simp] theorem specX (n : ℕ) : spec n X = PowerSeries.X := by
  change (((X:T).map (evalRingHom (n:ℂ))) : PS) = _
  rw [map_X,coe_X]

@[simp] theorem specLift (n : ℕ) (F : N) : spec n (liftP F) = (F:PS) := by
  change (((liftP F).map (evalRingHom (n:ℂ))) : PS) = _
  have e : (evalRingHom (n:ℂ)).comp C = RingHom.id ℂ := by
    ext x
    exact eval_C
  rw [liftP,map_map,e,map_id]

theorem specLow (D P H : N) (d k n : ℕ) :
    spec n (low D P H d k) =
    (k:PS)*((D:PS)*(H:PS)) - ((n:PS)+(d:PS)) *
      ((D:PS)*(H:PS)+PowerSeries.X*PowerSeries.derivative (D:PS)*(H:PS)-(P:PS)) +
      (1-(d:PS))*(PowerSeries.X*PowerSeries.derivative (H:PS)*(D:PS)) := by
  simp only [low,map_add,map_mul,map_sub,specLift,specC,eval_add,eval_X,eval_natCast,
    eval_sub,eval_one,map_one,map_natCast,coe_mul,J,W,coe_sub,coe_add,coe_X,
    PowerSeries.derivative_coe]

theorem ps_const {F : N} (h : F.eval 0=1) : PowerSeries.constantCoeff (F:PS)=1 := by
  rw [constantCoeff_coe,coeff_zero_eq_eval_zero,h]

theorem identityU {D : N} (hD : D.eval 0=1) :
    weightU D * (D:PS) = 1+PowerSeries.X := by
  rw [weightU,mul_assoc,PowerSeries.inv_mul_cancel _ (by rw [ps_const hD];norm_num),mul_one]

theorem identityR {D P H : N} (hD : D.eval 0=1)
    (hr : X*D*H=P*(X+1)) : R (weightU D) * (H:PS) = (P:PS) := by
  have hu := weightU0 hD
  have ni := PowerSeries.inv_mul_cancel (weightU D) (by rw [hu];norm_num)
  have hn : (1+PowerSeries.X:PS) ≠ 0 := by
    intro he
    have h := congrArg PowerSeries.constantCoeff he
    simp at h
  have h := congrArg (fun F : N => (F:PS)) hr
  simp only [coe_mul,coe_X,coe_add,coe_one] at h
  apply mul_right_cancel₀ hn
  rw [R]
  linear_combination h + PowerSeries.X*(H:PS)*(D:PS)*ni -
    PowerSeries.X*(H:PS)*(weightU D)⁻¹*identityU hD

def valAt (D H : N) (d n : ℕ) (F : T) : ℂ :=
  trf (weightU D) (scale (weightU D) (D:PS) (H:PS) d * spec n F) (n+d)

theorem valSum {ι : Type} (D H : N) (d n : ℕ) (F : ι → T) (s : Finset ι) :
    valAt D H d n (∑ i ∈ s,F i) = ∑ i ∈ s, valAt D H d n (F i) := by
  simp only [valAt,map_sum,Finset.mul_sum,trf_sum]

theorem valC (D H : N) (d n : ℕ) (F : T) (a : N) :
    valAt D H d n (C a * F) = a.eval (n:ℂ) * valAt D H d n F := by
  rw [valAt,valAt,map_mul,specC,mul_left_comm,trf_C_mul]

theorem val_step {D P H : N} (hD : D.eval 0=1) (hH : H.eval 0=1)
    (hr : X*D*H=P*(X+1)) (d n i : ℕ) (hi : i ≤ d) :
    valAt D H d n (step P H d i) = weighted D (n+i) := by
  rw [valAt,step,specLift,coe_mul,coe_pow,coe_pow,
    step_column (weightU0 hD) (ps_const hH) (identityR hD hr) _ _ _ _ hi]
  exact congrFun (trf_weighted D) _

theorem val_low {D P H : N} (hD : D.eval 0=1) (hH : H.eval 0=1)
    (hr : X*D*H=P*(X+1)) (d n k : ℕ) :
    valAt D H d n (X^k * low D P H d k) = 0 := by
  rw [valAt,map_mul,map_pow,specX,specLow]
  exact zero_column (weightU0 hD) (ps_const hD) (ps_const hH)
    (identityU hD) (identityR hD hr) d n k

theorem exacts {D P H : N} (hD : D.eval 0=1) (hP : P.eval 0=0)
    (hH : H.eval 0=1) (hr : X*D*H=P*(X+1)) {d : ℕ}
    (hd : D.natDegree + H.natDegree ≤ d) (hp : P.natDegree ≤ d) :
    ∃ a : Fin (d+1) → N, (∃ i, a i ≠ 0) ∧ ∀ n : ℕ,
      ∑ i, (a i).eval (n:ℂ)*weighted D (n+i.val) = 0 := by
  obtain ⟨a,b,ha,h⟩ := kernel hD hP hH hd hp
  refine ⟨a,ha,?_⟩
  intro n
  have hev := congrArg (valAt D H d n) h
  have vadd (s t : T) : valAt D H d n (s+t) = valAt D H d n s + valAt D H d n t := by
    simp only [valAt,map_add,mul_add, trf,add_mul]
  have vz : valAt D H d n 0 = 0 := by simp [valAt,trf]
  have v (i : Fin (d+1)) := val_step hD hH hr d n i (by omega)
  simp only [vadd,valSum,valC,v,val_low hD hH hr,mul_zero,Finset.sum_const_zero,add_zero,vz] at hev
  exact hev

#print axioms exacts
end LongJump.Cert

