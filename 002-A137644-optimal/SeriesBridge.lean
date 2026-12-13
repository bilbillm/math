import Family
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# A triangular Lagrange transform

For a series u(0) = 1 put R = X/u and δ = 1 - X u'/u. The coefficient
functional [Xⁿ](F δ uⁿ) is injective in F, turns multiplication by R
into a shift and turns (X/δ)d/dX into multiplication of the coefficients by n.
No analytic convergence or choice of inverse branches is required.
-/
noncomputable section
namespace LongJump
open PowerSeries
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

abbrev PS := PowerSeries ℂ

def R (u : PS) : PS := X*u⁻¹
def delta (u : PS) : PS := 1-X*derivative u*u⁻¹
def theta (u F : PS) : PS := X*derivative F*(delta u)⁻¹
def trf (u F : PS) (n : ℕ) : ℂ := coeff n (F * (delta u * u^n))

@[simp] theorem delta0 (u : PS) : constantCoeff (delta u) = 1 := by simp [delta]

theorem trf_C_mul (u F : PS) (a : ℂ) (n : ℕ) :
    trf u (C a * F) n = a * trf u F n := by
  rw [trf,trf,mul_assoc,coeff_C_mul]

theorem trf_sum {ι : Type} (u : PS) (f : ι → PS) (s : Finset ι) (n : ℕ) :
    trf u (∑ k ∈ s, f k) n = ∑ k ∈ s, trf u (f k) n := by
  simp only [trf, Finset.sum_mul, map_sum]

theorem coeff_first (F G : PS) (n : ℕ) (h : ∀ k < n, coeff k F=0) :
    coeff n (F*G) = coeff n F * constantCoeff G := by
  rw [coeff_mul, Finset.sum_eq_single (n,0)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨i,j⟩ hij hne
    simp only [Finset.mem_antidiagonal] at hij
    simp only [ne_eq,Prod.mk.injEq] at hne
    simp only [h i (by omega),zero_mul]
  · simp

theorem trf_injective {u : PS} (hu : constantCoeff u=1) :
    Function.Injective (trf u) := by
  intro F G he
  have hz : ∀ n, coeff n (F-G) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have e : trf u (F-G) n=0 := by
        simp only [trf,sub_mul,map_sub,sub_eq_zero]
        exact congrFun he n
      rw [trf,coeff_first _ _ _ ih] at e
      simpa [hu] using e
  exact sub_eq_zero.mp (PowerSeries.ext (fun n => by rw [hz,map_zero]))

theorem coeff_X_deriv (F : PS) (n : ℕ) :
    coeff n (X*derivative F) = (n:ℂ)*coeff n F := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem theta_aux {u : PS} (hu : constantCoeff u = 1) (F : PS) (n : ℕ) :
    X * derivative F * u^n =
      X * derivative (F*u^n) - C (n:ℂ) * (F*u^n) +
        C (n:ℂ) * (F*(delta u*u^n)) := by
  have h := PowerSeries.inv_mul_cancel u (by rw [hu];norm_num)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_pow, delta, map_natCast]
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one,pow_succ]
    linear_combination (F*X*derivative u*(↑(k+1:ℕ):PS)*u^k) * h

theorem trf_theta {u : PS} (hu : constantCoeff u=1) (F : PS) (n : ℕ) :
    trf u (theta u F) n = (n:ℂ)*trf u F n := by
  have hd := PowerSeries.inv_mul_cancel (delta u) (by rw [delta0];norm_num)
  rw [trf,theta,mul_assoc,← mul_assoc (delta u)⁻¹,hd,one_mul,theta_aux hu]
  rw [map_add, map_sub,coeff_C_mul,coeff_C_mul,coeff_X_deriv,sub_self,zero_add,trf]

theorem trf_theta_iter {u : PS} (hu : constantCoeff u=1) (F : PS) (k n : ℕ) :
    trf u ((theta u)^[k] F) n = (n:ℂ)^k*trf u F n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',trf_theta hu,ih,pow_succ]
    ring

@[simp] theorem trf_R_zero (u F : PS) : trf u (R u*F) 0 = 0 := by
  simp [trf,R]

theorem trf_R_succ {u : PS} (hu : constantCoeff u=1) (F : PS) (n : ℕ) :
    trf u (R u*F) (n+1) = trf u F n := by
  have h := PowerSeries.inv_mul_cancel u (by rw [hu];norm_num)
  rw [trf,trf,R,pow_succ]
  have e : X*u⁻¹*F*(delta u*(u^n*u)) = X*(F*(delta u*u^n)) := by
    linear_combination X*F*delta u*u^n*h
  rw [e,coeff_succ_X_mul]

theorem trf_R_pow {u : PS} (hu : constantCoeff u=1) (F : PS) (i n : ℕ) :
    trf u ((R u)^i*F) (n+i) = trf u F n := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',mul_assoc,← Nat.add_assoc,trf_R_succ hu,ih]

theorem trf_one {u : PS} (hu : constantCoeff u=1) (n : ℕ) :
    trf u 1 n = if n=0 then 1 else 0 := by
  by_cases hn : n=0
  · subst n; simp [trf]
  rw [ite_eq_right hn]
  have h := trf_theta hu 1 n
  have e : theta u 1=0 := by simp [theta]
  rw [e,show trf u 0 n=0 by simp [trf]] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hn)

theorem trf_R_delta {u : PS} (hu : constantCoeff u=1) (i n : ℕ) :
    trf u ((R u)^i) n = if i=n then 1 else 0 := by
  induction i generalizing n with
  | zero => simp [trf_one hu,eq_comm]
  | succ i ih =>
    rw [pow_succ']
    cases n with
    | zero => simp
    | succ n => simp only [trf_R_succ hu,ih,Nat.succ.injEq]

#print axioms trf_injective
#print axioms trf_theta
#print axioms trf_R_delta
end LongJump

