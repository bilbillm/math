import RFSpecial

/-! # The branch with a finite pole, using s=1/t as local coordinate -/
noncomputable section
namespace LongJump.RF
open Polynomial Place IntermediateField Module
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

variable {P : ℂ[X]} {x : V} {n r h : ℕ}

lemma t_ne : t ≠ 0 := RatFunc.X_ne_zero
lemma d_inv_ne {x : V} (hx : diff x ≠ 0) : diff x⁻¹ ≠ 0 := by
  have hn : x ≠ 0 := by intro e;apply hx;rw [e,map_zero]
  rw [Derivation.leibniz_inv,smul_eq_mul]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hn))) hx

def ip (a : ℂ) : Place := ⟨t⁻¹,a,d_inv_ne (by rw [dt];exact one_ne_zero)⟩

lemma ip_t : (ip 0).Exact (-1) t := by
  have he : (ip 0).z=t⁻¹ := by simp [ip,z]
  have h := (Exact.one _).div (Exact.coord (ip 0))
  simpa only [he,zero_sub,one_div,inv_inv] using h

lemma ip_Y : (ip 0).Exact (-1) Y := by
  rw [Y,add_comm]
  exact ip_t.add (Exact.one _).ge (by decide)

lemma ip_t_val : (ip (-1)).Germ t (-1) := by
  have h : (ip (-1)).Germ t⁻¹ (-1) := Germ.coord _
  simpa using h.inv (by norm_num)

lemma ip_Y_one : (ip (-1)).Exact 1 Y := by
  have h1 : (ip (-1)).z=1+t⁻¹ := by simp [ip,z,add_comm]
  have h := ((lead_zero.mpr ip_t_val).exact_ (by norm_num)).mul (Exact.coord _)
  rw [h1,zero_add,mul_add,mul_one,mul_inv_cancel₀ t_ne,add_comm] at h
  exact h

lemma poly_infty {p : ℂ[X]} (hp : p ≠ 0) :
    (ip 0).Exact (-(p.natDegree:ℤ)) (poly p) := by
  have e : poly p = ∑ i ∈ Finset.range (p.natDegree+1), cc (p.coeff i)*t^i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp only [map_sum,map_mul,map_pow,polyC,polyX]
  rw [e,Finset.sum_range_succ,add_comm (G:=V)]
  have hh := (ip_t.pow p.natDegree).const_mul
    (show p.coeff p.natDegree ≠ 0 by rw [coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp)
  rw [mul_neg,mul_one] at hh
  refine hh.add (l:=-(p.natDegree:ℤ)+1) (Ge.sum ?_) (by omega)
  intro j hj
  have := Finset.mem_range.mp hj
  have h := (ip_t.pow j).ge.const_mul (p.coeff j)
  rw [mul_neg,mul_one] at h
  exact h.mono (by omega)

lemma coprime_Y (hp : P.eval (-1) ≠ 0) : IsCoprime P (X+1) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro a
  by_cases ha : a = -1
  · subst a;left;simpa using hp
  right
  simp only [coe_aeval_eq_eval,eval_add,eval_X,eval_one]
  exact fun h => ha (by linear_combination h)

lemma map_rank (he : x=poly P/Y) (hd : P.natDegree=n+1)
    (hp : P.eval (-1) ≠ 0) : finrank (K x) V=n+1 := by
  have hp0 : P ≠ 0 := by intro e;simp [e] at hp
  have hh : (X+1:ℂ[X]).natDegree=1 := by simp
  have hh0 : (X+1:ℂ[X]) ≠ 0 := by intro e;simp [e] at hh
  exact (field_rank hp0 hh0 (coprime_Y hp) (by omega)
    (by rw [he,map_add,polyX,map_one,Y,add_comm t])).trans hd

theorem pole_cyclic (he : x=poly P/Y) (hx : diff x ≠ 0)
    (hd : P.natDegree=n+1) (hn : 0 < n) (hp : P.eval (-1) ≠ 0) :
    U x (mapF x) = ⊤ := by
  have hp0 : P ≠ 0 := by intro e;simp [e] at hp
  have hx0 : x ≠ 0 := by intro h;apply hx;rw [h,map_zero]
  have he' : ∃ c ∈ K x, ∀ v, E x⁻¹ v=c*E x v := by
    refine ⟨-1,neg_mem (one_mem _),fun v => ?_⟩
    rw [E_apply,E_apply,Derivation.leibniz_inv,smul_eq_mul]
    field_simp
  have hx' : x⁻¹=Y/poly P := by rw [he,inv_div]
  have hP : (ip (-1)).Exact 0 (poly P) := by
    rw [← RatFunc.aeval_X_left_eq_algebraMap]
    exact (lead_zero.mpr (ip_t_val.aeval_at P)).exact_ hp
  have hα : (ip (-1)).Exact 1 x⁻¹ := by
    rw [hx'];simpa only [sub_zero] using ip_Y_one.div hP
  have hβ : (ip 0).Exact (n:ℤ) x⁻¹ := by
    rw [hx']
    have h := ip_Y.div (poly_infty hp0)
    rw [hd,show (-1:ℤ) - -((n+1:ℕ):ℤ)=(n:ℤ) by omega] at h
    exact h
  have hc : (1:ℂ) ≠ (-1:ℂ)/n := by
    have he0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    intro h
    have hn' : (n:ℂ) = -1 := by simpa using (eq_div_iff he0).mp h
    have : (n:ℝ) = -1 := by exact_mod_cast hn'
    have : (n:ℝ) ≥ 0 := by positivity
    linarith
  apply cyclic_log hx (d_inv_ne hx) (K_inverse x) he' (inv_primitive t_primitive)
    (map_rank he hd hp) hn (ds:=(ip (-1)).ds) hα ip_Y_one
    {0} (fun _ => n) (fun _ _ => hn) (by simp) ?_ _ hc
  · intro a ha
    have : a=0 := Finset.mem_singleton.mp ha
    subst a
    have h := log_term hβ (by exact_mod_cast hn.ne') ip_Y
    simpa [ip] using h
  · intro a ha
    have : a=0 := Finset.mem_singleton.mp ha
    subst a
    exact hβ

#print axioms pole_cyclic
end LongJump.RF
