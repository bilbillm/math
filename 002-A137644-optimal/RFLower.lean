import RFPole

/-! # Counting critical multiplicities for a simple zero fibre -/
noncomputable section
namespace LongJump.RF
open Polynomial Place
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {P : ℂ[X]} {x : V} {n r h : ℕ}

def crit (P : ℂ[X]) := (X+1)*derivative P-P

lemma degree_crit (hd : P.natDegree=n+1) (hn : 0 < n) :
    (crit P).natDegree=n+1 := by
  have hp : P ≠ 0 := by intro h;simp [h] at hd
  have hq : (derivative P).natDegree=n := by rw [natDegree_derivative,hd];omega
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  apply le_antisymm
  · apply (natDegree_sub_le _ _).trans
    have he : ((X+1)*derivative P).natDegree ≤ (X+1:ℂ[X]).natDegree +
        (derivative P).natDegree := natDegree_mul_le
    rw [show (X+1:ℂ[X]).natDegree=1 by simp,hq] at he
    omega
  apply le_natDegree_of_ne_zero
  have e : (crit P).coeff (n+1) = P.coeff (n+1)*(n:ℂ) := by
    rw [crit,add_mul,one_mul,coeff_sub,coeff_add,coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (show (derivative P).natDegree < n+1 by omega),
      coeff_derivative]
    ring
  rw [e,← hd,coeff_natDegree]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) hn'

lemma eval_crit (P : ℂ[X]) (a : ℂ) :
    (crit P).eval a=(a+1)*(derivative P).eval a - P.eval a := by simp [crit]

lemma crit_d (he : x=poly P/Y) : diff x=poly (crit P)/Y^2 := by
  rw [he,Derivation.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,dpoly,
    Y,map_add,Derivation.map_one_eq_zero,dt,crit,map_sub,map_mul,map_add,polyX,map_one]
  simp only [div_eq_mul_inv,inv_pow]
  ring

lemma root_crit_site (he : x=poly P/Y) (hsep : P.Separable) (hp : P.eval (-1) ≠ 0)
    (hc : crit P ≠ 0) (a : ℂ) (ha : a ∈ (crit P).roots.toFinset) :
    Site x a ((crit P).rootMultiplicity a) := by
  have h0 : (crit P).eval a=0 := (mem_roots hc).mp (Multiset.mem_toFinset.mp ha)
  rw [eval_crit] at h0
  have hne : a ≠ -1 := by intro h;subst a;simp [hp] at h0
  have hn : a+1 ≠ 0 := by intro h;apply hne;linear_combination h
  have hn' : 1+a ≠ 0 := by rw [add_comm];exact hn
  have hpa : P.eval a ≠ 0 := by
    intro e
    apply mul_ne_zero hn (simple_nonzero hsep e)
    rwa [e,sub_zero] at h0
  constructor
  · refine ⟨_,div_ne_zero hpa hn',?_⟩
    rw [he]
    exact (poly_at a P).div (y_germ a) hn'
  · rw [crit_d he]
    simpa only [mul_zero,sub_zero] using (poly_order a hc).div ((y_unit hne).pow 2)

theorem pole_lower (he : x=poly P/Y) (hx : diff x ≠ 0)
    (hd : P.natDegree=n+1) (hn : 0 < n) (hsep : P.Separable)
    (hp : P.eval (-1) ≠ 0) (hr : Eqn x (mapF x) r h) :
    n+1 ≤ r ∧ n ≤ h := by
  have hu := pole_cyclic he hx hd hn hp
  have dh := degree_of_cyclic hx hu hr
  have df := map_rank he hd hp
  have dv := degree_crit hd hn
  have hc : crit P ≠ 0 := by intro e;simp [e] at dv
  have hw := (width_at_sites hx hu hr _ _ (root_crit_site he hsep hp hc)).1
  rw [mult_total,dv] at hw
  exact ⟨hw,by omega⟩

lemma reduce_map {D : ℂ[X]} {e : ℕ} (hr : X*D*(X+1)^e=P*(X+1)) :
    mapR D=poly P/Y^e := by
  have h := congrArg poly hr
  simp only [map_mul,map_pow,map_add,map_one,polyX] at h
  rw [show t+1=Y by rw [Y,add_comm]] at h
  rw [mapR,show 1+t=Y from rfl,div_eq_div_iff yn (pow_ne_zero _ yn)]
  exact h

theorem simple_lower {D : ℂ[X]} {e : ℕ} (he : e=0 ∨ e=1)
    (hd0 : D.eval 0=1) (hr : X*D*(X+1)^e=P*(X+1))
    (hd : P.natDegree=n+1) (hn : 0 < n) (hsep : P.Separable)
    (hp : P.eval (-1) ≠ 0) (hp' : e=0 → (derivative P).eval (-1) ≠ 0)
    (hrel : HasRelation (weighted D) r h) :
    n+1 ≤ r ∧ n ≤ h := by
  have heq := equation hd0 hrel
  have hx := (bridge hd0).1
  have hv := reduce_map hr
  rcases he with rfl|rfl
  · rw [pow_zero,div_one] at hv
    exact polynomial_lower hv hx hd hn hsep hp (hp' rfl) heq
  · rw [pow_one] at hv
    exact pole_lower hv hx hd hn hsep hp heq

#print axioms pole_lower
#print axioms simple_lower
end LongJump.RF
