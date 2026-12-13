import CertTransport

/-! # A normalized recurrence for every allowed weight and jump length -/
noncomputable section
namespace LongJump
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option linter.unusedSimpArgs false

def HasRelation (a : ℕ → ℂ) (r h : ℕ) : Prop :=
  ∃ p : ℕ → Polynomial ℂ, p 0 ≠ 0 ∧ p r ≠ 0 ∧
    (∀ i ≤ r, (p i).natDegree ≤ h) ∧ Eventual a r p

theorem trim {a : ℕ → ℂ} {d h : ℕ} {p : ℕ → Polynomial ℂ}
    (he : Eventual a d p) (hn : ∃ i ≤ d, p i ≠ 0)
    (hd : ∀ i ≤ d, (p i).natDegree ≤ h) :
    ∃ r ≤ d, HasRelation a r h := by
  induction d generalizing p with
  | zero =>
    obtain ⟨i,hi,hn⟩ := hn
    have : i=0 := by omega
    subst i
    exact ⟨0,le_rfl,p,hn,hn,hd,he⟩
  | succ d ih =>
    by_cases htop : p (d+1) = 0
    · have e : Eventual a d p := by
        obtain ⟨N,hN⟩ := he
        refine ⟨N,?_⟩
        intro n hn
        have t := hN n hn
        rw [Finset.sum_range_succ,htop,eval_zero,zero_mul,add_zero] at t
        exact t
      obtain ⟨i,hi,hn⟩ := hn
      have hi' : i ≤ d := by
        by_contra h
        exact hn ((show i=d+1 by omega) ▸ htop)
      obtain ⟨r,hr,hR⟩ := ih e ⟨i,hi',hn⟩ (fun j hj => hd j (by omega))
      exact ⟨r,by omega,hR⟩
    by_cases hbot : p 0 = 0
    · let q : ℕ → Polynomial ℂ := fun i => (p (i+1)).comp (X+C (-1))
      have qd (i : ℕ) (hi : i ≤ d) : (q i).natDegree ≤ h := by
        dsimp [q]
        rw [natDegree_comp,natDegree_X_add_C,mul_one]
        exact hd (i+1) (by omega)
      have qn : q d ≠ 0 := by
        simpa only [q,ne_eq,comp_X_add_C_eq_zero_iff] using htop
      have qe : Eventual a d q := by
        obtain ⟨N,hN⟩ := he
        refine ⟨N+1,?_⟩
        rintro (_|n) hn
        · omega
        have e := hN n (by omega)
        rw [Finset.sum_range_succ',hbot,eval_zero,zero_mul,add_zero] at e
        rw [← e]
        apply Finset.sum_congr rfl
        intro i _
        rw [show n.succ+i=n+(i+1) by omega]
        simp [q,eval_comp]
      obtain ⟨r,hr,hR⟩ := ih qe ⟨d,le_rfl,qn⟩ qd
      exact ⟨r,by omega,hR⟩
    · exact ⟨d+1,le_rfl,p,hbot,htop,hd,he⟩

theorem witness {D P H : Polynomial ℂ} (hD : D.eval 0=1) (hP : P.eval 0=0)
    (hH : H.eval 0=1) (hr : X*D*H=P*(X+1)) {d : ℕ}
    (hd : D.natDegree + H.natDegree ≤ d) (hp : P.natDegree ≤ d) :
    ∃ r ≤ d, ∃ h : ℕ, HasRelation (weighted D) r h := by
  obtain ⟨a,⟨j,hj⟩,he⟩ := Cert.exacts hD hP hH hr hd hp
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

/-- The all-parameter upper bound, not yet the minimality statement. -/
theorem long_jump_upper {m : ℕ} {q : ℝ} (hm : 2 ≤ m) (hq : 0 < q) :
    ∃ r ≤ (if Even m ∧ q=2 then m else m+1), ∃ h : ℕ,
      HasRelation (weighted (D m q)) r h := by
  obtain ⟨P,e,he,he0,hr,h0,_,_,_,_,_,hp⟩ := profile hm hq
  apply witness (D_zero hm q) h0 _ hr _ hp.le
  · simp
  · rw [degreeD hm hq,natDegree_pow]
    have ht : (X+1:ℂ[X]).natDegree = 1 := by simp
    rw [ht,mul_one,target]
    split
    · rename_i h;rw [he0.mpr h, Nat.add_zero]
    · omega

#print axioms trim
#print axioms witness
#print axioms long_jump_upper
end LongJump

