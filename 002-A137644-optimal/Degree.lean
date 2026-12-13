import EulerRelation

/-! # Coefficient degree at most d−1, at a possibly larger width -/
noncomputable section
namespace LongJump
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {d r : ℕ}

def row (a : Fin d → ℂ) (i : ℕ) : ℂ[X] :=
  ((degreeLTEquiv ℂ d).symm a).val.comp (X+C (i:ℂ))

theorem eval_row (a : Fin d → ℂ) (i n : ℕ) :
    (row a i).eval (n:ℂ) = ∑ j, a j * ((n:ℂ)+(i:ℂ))^j.val := by
  rw [row,eval_comp,eval_add,eval_X,eval_C,
    eval_eq_sum_degreeLTEquiv ((degreeLTEquiv ℂ d).symm a).property]
  simp

theorem row_degree (hd : 0<d) (a : Fin d → ℂ) (i : ℕ) :
    (row a i).natDegree ≤ d-1 := by
  rw [row,natDegree_comp,natDegree_X_add_C,mul_one]
  by_cases he : ((degreeLTEquiv ℂ d).symm a).val = 0
  · rw [he,natDegree_zero];omega
  have h := (natDegree_lt_iff_degree_lt he).mpr
    (mem_degreeLT.mp ((degreeLTEquiv ℂ d).symm a).property)
  omega

theorem row_nonzero (a : Fin d → ℂ) (i : ℕ) (j : Fin d) (hj : a j ≠ 0) :
    row a i ≠ 0 := by
  intro h
  rw [row,comp_X_add_C_eq_zero_iff] at h
  have e := (degreeLTEquiv_eq_zero_iff_eq_zero
    ((degreeLTEquiv ℂ d).symm a).property).mpr h
  change (degreeLTEquiv ℂ d) ((degreeLTEquiv ℂ d).symm a) = 0 at e
  rw [LinearEquiv.apply_symm_apply] at e
  exact hj (congrFun e j)

theorem trf_array {u : PS} (hu : PowerSeries.constantCoeff u=1) (F : PS)
    (a : Fin (r+1) → Fin d → ℂ) (b : Fin (r+1) → ℂ)
    (h : (∑ i, ∑ k, PowerSeries.C (a i k) *
        (R u^(r-i.val) * (theta u)^[k.val] F)) +
      (∑ i, PowerSeries.C (b i) * R u^i.val) = 0) (n : ℕ) (hn : 1 ≤ n) :
    (∑ i, (row (a i) i.val).eval (n:ℂ) * trf u F (n+i.val)) = 0 := by
  have htr := congrArg (fun G : PS => trf u G (n+r)) h
  have ta (G K : PS) : trf u (G+K) (n+r) = trf u G (n+r)+trf u K (n+r) := by
    simp only [trf,add_mul,map_add]
  have tz : trf u 0 (n+r)=0 := by simp [trf]
  have td (i : Fin (r+1)) : trf u (R u^i.val) (n+r) = 0 := by
    rw [trf_R_delta hu,ite_eq_right (by omega)]
  have ti (i : Fin (r+1)) (k : Fin d) :
      trf u (R u^(r-i.val) * (theta u)^[k.val] F) (n+r) =
      ((n:ℂ)+i.val)^k.val * trf u F (n+i.val) := by
    rw [show n+r=n+i.val+(r-i.val) by omega,trf_R_pow hu,
      trf_theta_iter hu,Nat.cast_add]
  simp only [ta,tz,trf_sum,trf_C_mul,td,ti,mul_zero,Finset.sum_const_zero,add_zero] at htr
  simp only [eval_row,Finset.sum_mul,mul_assoc]
  exact htr

theorem degree_witness {D P H : Polynomial ℂ} (hd : 0 < d)
    (hp : P.natDegree ≤ d) (hh : H.natDegree ≤ d)
    (hp0 : P.eval 0=0) (hp1 : (Polynomial.derivative P).eval 0 = 1)
    (hh0 : H.eval 0=1) (hd0 : D.eval 0=1)
    (hr : Polynomial.X*D*H=P*(Polynomial.X+1)) :
    ∃ r : ℕ, HasRelation (weighted D) r (d-1) := by
  obtain ⟨r,a,b,⟨i,k,hik⟩,h⟩ := existence_ode hp hh hp0 hp1 hh0 hd0 hr
  let p : ℕ → ℂ[X] := fun j =>
    if hj : j < r+1 then row (a ⟨j,hj⟩) j else 0
  have he : Eventual (weighted D) r p := by
    refine ⟨1,?_⟩
    intro n hn
    rw [← Fin.sum_univ_eq_sum_range]
    have h' := trf_array (weightU0 hd0) (weightF D) a b h n hn
    rw [trf_weighted] at h'
    simpa only [p,Fin.isLt,dite_eq_left,Fin.eta] using h'
  have pn : p i.val ≠ 0 := by
    simpa only [p,Fin.isLt,dite_eq_left,Fin.eta] using row_nonzero (a i) i.val k hik
  have pd (j : ℕ) (hj : j ≤ r) : (p j).natDegree ≤ d-1 := by
    simpa only [p,dite_eq_left (by omega : j < r+1)] using
      row_degree hd (a ⟨j,by omega⟩) j
  obtain ⟨s,_,hs⟩ := trim he ⟨i.val,by omega,pn⟩ pd
  exact ⟨s,hs⟩

/-- Degree upper bound for the full positive-real weighted family. -/
theorem long_jump_degree_upper {m : ℕ} {q : ℝ} (hm : 2 ≤ m) (hq : 0 < q) :
    ∃ r : ℕ, HasRelation (weighted (D m q)) r
      ((if Even m ∧ q=2 then m else m+1)-1) := by
  obtain ⟨P,e,he,_,hr,h0,h1,_,_,_,_,hp⟩ := profile hm hq
  have ht : 0 < target m q := by unfold target;split<;>omega
  apply degree_witness ht hp.le _ h0 h1 _ (D_zero hm q) hr
  · rw [natDegree_pow,show (X+1:ℂ[X]).natDegree=1 by simp,mul_one]
    omega
  · simp

#print axioms trf_array
#print axioms degree_witness
#print axioms long_jump_degree_upper
end LongJump

