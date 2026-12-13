import SeriesBridge

/-! # Why each triangular certificate column contributes zero -/
noncomputable section
namespace LongJump.Cert
open PowerSeries
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

variable {u D P H : PS} {n d k : ℕ}

theorem transportJ (hu : constantCoeff u=1)
    (hD : u*D=1+X) (hP : R u * H=P) :
    D * H + X * derivative D * H - P = D*H*delta u := by
  have h := congrArg (fun F : PS => derivative F) hD
  simp only [Derivation.leibniz,smul_eq_mul,map_add,derivative_one,derivative_X,zero_add] at h
  have hi := PowerSeries.inv_mul_cancel u (by rw [hu];norm_num)
  rw [← hP,R,delta]
  linear_combination X*H*u⁻¹*h - X*H*derivative D*hi

theorem euler_power (F : PS) (k : ℕ) :
    F * derivative (F^k) = (k:PS)*F^k*derivative F := by
  rw [derivative_pow]
  cases k with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one,pow_succ];ring

def auxG (H : PS) (d k : ℕ) : PS := X^k*H*(H^d)⁻¹
def scale (u D H : PS) (d : ℕ) : PS := (D⁻¹*(delta u)⁻¹)*(H^d)⁻¹

theorem auxG_mul (hH : constantCoeff H=1) (d k : ℕ) :
    auxG H d k * H^d = X^k*H := by
  have hi := PowerSeries.inv_mul_cancel (H^d) (by simp [hH])
  rw [auxG,mul_assoc,hi,mul_one]

theorem auxG_deriv (hH : constantCoeff H=1) (d k : ℕ) :
    X * derivative (auxG H d k) * H^d =
    X^k*((k:PS)*H + (1-(d:PS))*X*derivative H) := by
  have h := congrArg (fun F : PS => derivative F) (auxG_mul hH d k)
  simp only [Derivation.leibniz,smul_eq_mul] at h
  have hn : H ≠ 0 := by intro hz; simp [hz] at hH
  have he := euler_power (X:PS) k
  rw [derivative_X,mul_one] at he
  apply mul_right_cancel₀ hn
  linear_combination X*H*h - X*auxG H d k*euler_power H d -
    (d:PS)*X*derivative H*auxG_mul hH d k + H^2*he

theorem scale_mul (hD : constantCoeff D=1) (hH : constantCoeff H=1)
    (u : PS) (d : ℕ) : scale u D H d * (D * delta u * H^d) = 1 := by
  have iD := PowerSeries.inv_mul_cancel D (by rw [hD];norm_num)
  have ih := PowerSeries.inv_mul_cancel (H^d) (by simp [hH])
  have iδ := PowerSeries.inv_mul_cancel (delta u) (by rw [delta0];norm_num)
  calc
    _ = (D⁻¹ * D) * ((delta u)⁻¹ * delta u) * ((H^d)⁻¹*H^d) := by unfold scale; ring
    _ = _ := by rw [iD,ih,iδ];ring

theorem zero_column_identity (hD : constantCoeff D=1) (hH : constantCoeff H=1)
    (u : PS) (d n k : ℕ) :
    scale u D H d * (X^k * ((k:PS)*(D*H) - ((n:PS)+(d:PS))*(D*H*delta u)
        + (1-(d:PS))*(X*derivative H*D))) =
    theta u (auxG H d k) - ((n:PS)+(d:PS))*auxG H d k := by
  have h := scale_mul hD hH u d
  have nz : D * delta u * H^d ≠ 0 := by intro he; simp [he] at h
  have hi := PowerSeries.inv_mul_cancel (delta u) (by rw [delta0];norm_num)
  apply mul_right_cancel₀ nz
  rw [theta]
  linear_combination (X^k * ((k:PS)*(D*H) - ((n:PS)+(d:PS))*(D*H*delta u)
    + (1-(d:PS))*(X*derivative H*D)))*h - X*derivative (auxG H d k)*D*H^d*hi -
    D*auxG_deriv hH d k + ((n:PS)+(d:PS))*D*delta u*auxG_mul hH d k

theorem trf_sub (u F G : PS) (n : ℕ) :
    trf u (F-G) n = trf u F n - trf u G n := by
  simp only [trf,sub_mul,map_sub]

theorem zero_column (hu : constantCoeff u=1)
    (hd : constantCoeff D=1) (hh : constantCoeff H=1)
    (hD : u*D=1+X) (hP : R u * H=P) (d n k : ℕ) :
    trf u (scale u D H d * (X^k * ((k:PS)*(D*H) -
      ((n:PS)+(d:PS))*(D*H + X*derivative D*H - P) +
      (1-(d:PS))*(X*derivative H*D)))) (n+d) = 0 := by
  rw [transportJ hu hD hP,zero_column_identity hd hh,trf_sub,trf_theta hu]
  have e : (n:PS)+(d:PS)=C ((n:ℂ)+(d:ℂ)) := by rw [map_add,map_natCast,map_natCast]
  rw [e,trf_C_mul,Nat.cast_add,sub_self]

theorem step_column (hu : constantCoeff u=1) (hh : constantCoeff H=1)
    (hP : R u * H=P) (D : PS) (d n i : ℕ) (hi : i ≤ d) :
    trf u (scale u D H d * (H^i*P^(d-i))) (n+d) =
    trf u (D⁻¹*(delta u)⁻¹) (n+i) := by
  have ih := PowerSeries.inv_mul_cancel (H^d) (by simp [hh])
  rw [← hP,mul_pow]
  have e : scale u D H d * (H^i*(R u^(d-i)*H^(d-i))) =
      R u^(d-i)*(D⁻¹*(delta u)⁻¹) := by
    calc
      _ = R u^(d-i)*(D⁻¹*(delta u)⁻¹)*((H^d)⁻¹*(H^i*H^(d-i))) := by unfold scale;ring
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le hi,ih,mul_one]
  rw [e, show n+d=n+i+(d-i) by omega,trf_R_pow hu]

#print axioms zero_column
#print axioms step_column
end LongJump.Cert

