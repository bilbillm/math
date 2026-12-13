import GeneralTransport

/-! # Separate sharp bounds for arbitrary polynomial denominators -/
noncomputable section
namespace LongJump
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 3000000

lemma reindex {D : ℂ[X]} {d : ℕ} (a : Fin (d+1) → ℂ[X]) (ha : ∃ j, a j ≠ 0)
    (he : ∀ n : ℕ, ∑ i, (a i).eval (n:ℂ)*weighted D (n+i.val) = 0) :
    ∃ r ≤ d, ∃ h : ℕ, HasRelation (weighted D) r h := by
  obtain ⟨j,hj⟩ := ha
  let p : ℕ → Polynomial ℂ := fun i =>
    if h : i < d+1 then a ⟨i,h⟩ else 0
  have e : Eventual (weighted D) d p := by
    refine ⟨0,?_⟩
    intro n _
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [p,Fin.isLt,dite_eq_left,Fin.eta] using he n
  have pn : p j.val ≠ 0 := by simpa only [p,Fin.isLt,dite_eq_left,Fin.eta] using hj
  let h := ∑ i ∈ Finset.range (d+1), (p i).natDegree
  have ph (i : ℕ) (hi : i ≤ d) : (p i).natDegree ≤ h :=
    Finset.single_le_sum (f:=fun k => (p k).natDegree)
      (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  obtain ⟨r,hr,hR⟩ := trim e ⟨j.val,by omega,pn⟩ ph
  exact ⟨r,hr,h,hR⟩

/-- The unrestricted rational-map theorem. A repeated root of P contributes
    to the lower bound on coefficient degree with its full multiplicity, but
    to the lower bound on shift width only once. -/
theorem general_minima {D P : ℂ[X]} {e : ℕ}
    (hd : D.eval 0=1) (hnd : 0 < D.natDegree)
    (he : e=0 ∨ e=1) (hr : X*D*(X+1)^e=P*(X+1))
    (hp : P.eval (-1) ≠ 0) (hp' : e=0 → (derivative P).eval (-1) ≠ 0) :
    (∃ h, HasRelation (weighted D) P.roots.toFinset.card h) ∧
    (∃ r, HasRelation (weighted D) r (P.natDegree - 1)) ∧
    (∀ r h, HasRelation (weighted D) r h →
      P.roots.toFinset.card ≤ r ∧ P.natDegree - 1 ≤ h) := by
  have h0 : P.eval 0=0 := by
    have h := congrArg (eval (0:ℂ)) hr
    simpa using h.symm
  have h1 : (derivative P).eval 0=1 := by
    have h := congrArg (fun p : ℂ[X] => (derivative p).eval 0) hr
    simpa [derivative_mul,hd,h0] using h.symm
  have hn : P ≠ 0 := by intro h;simp [h] at hp
  have hdn : D ≠ 0 := by intro h;simp [h] at hd
  have hy : (X+1:ℂ[X]).natDegree=1 := by simp
  have hyn : (X+1:ℂ[X]) ≠ 0 := by intro h;simp [h] at hy
  have hdeg : P.natDegree = D.natDegree + e := by
    have h := congrArg natDegree hr
    rw [natDegree_mul (mul_ne_zero X_ne_zero hdn) (pow_ne_zero e hyn),
      natDegree_mul X_ne_zero hdn,natDegree_X,natDegree_pow,
      natDegree_mul hn hyn,hy,mul_one] at h
    omega
  have hpdeg : 0 < P.natDegree := by omega
  have hh : ((X+1:ℂ[X])^e).natDegree ≤ P.natDegree := by
    rw [natDegree_pow,hy,mul_one];omega
  have hh0 : ((X+1:ℂ[X])^e).eval 0=1 := by simp
  have hlower (r h : ℕ) (hrel : HasRelation (weighted D) r h) :
      P.roots.toFinset.card ≤ r ∧ P.natDegree - 1 ≤ h := by
    have heq := RF.equation hd hrel
    have hx := (RF.bridge hd).1
    have hv := RF.reduce_map hr
    have hnat : P.natDegree = P.natDegree - 1 + 1 := by omega
    rcases he with rfl|rfl
    · rw [pow_zero,div_one] at hv
      exact RF.polynomial_general hv hx hnat hp (hp' rfl) heq
    · rw [pow_one] at hv
      exact RF.pole_general hv hx hnat (by omega) hp heq
  refine ⟨?_,degree_witness hpdeg le_rfl hh h0 h1 hh0 hd hr,hlower⟩
  obtain ⟨U⟩ := Cert.reduction he h0 h1 hr
  obtain ⟨a,ha,ha'⟩ := Cert.red_exacts U hd h0 hh0 hr le_rfl hh hpdeg
  obtain ⟨r,hrr,h,hrel⟩ := reindex a ha ha'
  have hr' := le_antisymm hrr (hlower r h hrel).1
  exact ⟨h,hr' ▸ hrel⟩

#print axioms general_minima
end LongJump
