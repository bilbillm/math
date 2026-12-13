import GeneralLower

/-! # The squarefree reduction needed for the sharp width bound -/
noncomputable section
namespace LongJump.Cert
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 3800000
variable {D P H : N} {e : ℕ}

lemma split_root (hp : P.eval 0=0) (hp1 : (derivative P).eval 0=1) :
    ∃ S G L : N, P=S*G ∧ derivative P=G*L ∧ S.natDegree=P.roots.toFinset.card ∧
      S ≠ 0 ∧ G.eval 0 ≠ 0 ∧ S.eval 0=0 := by
  have ht : derivative P ≠ 0 := by intro he;simp [he] at hp1
  have hn : P ≠ 0 := by intro he;simp [he] at ht
  let S := ∏ a ∈ P.roots.toFinset, (X-C a)
  have hs : S ≠ 0 := (monic_prod_X_sub_C (fun a : ℂ => a) P.roots.toFinset).ne_zero
  have hsr : S.roots=P.roots.toFinset.val := roots_prod_X_sub_C _
  have hd : S.natDegree=P.roots.toFinset.card := by
    rw [(IsAlgClosed.splits S).natDegree_eq_card_roots,hsr];rfl
  have hdiv : S ∣ P := by
    rw [IsAlgClosed.dvd_iff_roots_le_roots hs hn,hsr,Multiset.toFinset_val]
    exact Multiset.dedup_le _
  have hmul : P ∣ S*derivative P := by
    rw [IsAlgClosed.dvd_iff_roots_le_roots hn (mul_ne_zero hs ht),Multiset.le_iff_count]
    intro a
    rw [Polynomial.count_roots,Polynomial.count_roots,rootMultiplicity_mul (mul_ne_zero hs ht)]
    by_cases ha : P.IsRoot a
    · have h1 : S.rootMultiplicity a=1 := by
        rw [← Polynomial.count_roots,hsr]
        exact Multiset.count_eq_one_of_mem P.roots.toFinset.nodup
          (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ha))
      have h2 := RF.mult_deriv hn ht (show P.eval a=0 from ha)
      omega
    rw [rootMultiplicity_eq_zero ha]
    omega
  obtain ⟨G,hg⟩ := hdiv
  obtain ⟨L,hl⟩ := hmul
  conv_rhs at hl => rw [hg,mul_assoc]
  have hgl := mul_left_cancel₀ hs hl
  have hg0 : G.eval 0 ≠ 0 := by
    intro e
    rw [hgl,eval_mul,e,zero_mul] at hp1
    exact zero_ne_one hp1
  rw [hg,eval_mul] at hp
  exact ⟨S,G,L,hg,hgl,hd,hs,hg0,(mul_eq_zero.mp hp).resolve_right hg0⟩

structure Reduction (D P H : N) (r : ℕ) where
  G : N
  A : N
  B : N
  V : N
  Z : N
  nz : G.eval 0 ≠ 0
  first : D*H = A*G
  middle : J D P H = B*G
  last : W D H = V*G
  correction : X * derivative G * A = Z*G
  db : A.natDegree ≤ r
  dj : B.natDegree ≤ r
  dw : V.natDegree ≤ r
  dz : Z.natDegree ≤ r

lemma reduction (he : e=0 ∨ e=1) (hp : P.eval 0=0)
    (hp1 : (derivative P).eval 0=1) (hr : X*D*(X+1)^e=P*(X+1)) :
    Nonempty (Reduction D P ((X+1)^e) P.roots.toFinset.card) := by
  obtain ⟨S,G,L,hsg,hgl,hsd,hs,hg0,hs0⟩ := split_root hp hp1
  have hg : G ≠ 0 := by intro eh;simp [eh] at hg0
  have hp' : derivative P ≠ 0 := by intro eh;simp [eh] at hp1
  have hl : L ≠ 0 := by intro eh;simp [hgl,eh] at hp'
  have hx : (X:N) ∣ S := by rw [X_dvd_iff,coeff_zero_eq_eval_zero,hs0]
  obtain ⟨M,hm⟩ := hx
  let A := M*(X+1)
  let H : N := (X+1)^e
  let V := C (e:ℂ)*S
  let B := (X+1)*L - V
  let Z := (X+1)*(L-derivative S)
  have hy : (X+1:N).natDegree=1 := by simp
  have ha : D*H = A*G := by
    apply mul_left_cancel₀ (show (X:N) ≠ 0 from X_ne_zero)
    rw [← mul_assoc,show H=(X+1)^e from rfl,hr,hsg,hm]
    dsimp [A];ring
  have hv : W D H=V*G := by
    rcases he with h|h
    · simp [W,H,V,h]
    · simp only [h,pow_one] at hr
      simp only [W,H,V,h,pow_one,derivative_add,derivative_X,derivative_one,add_zero,
        Nat.cast_one,map_one,one_mul,mul_one]
      rw [← hsg]
      exact mul_right_cancel₀ (show (X+1:N) ≠ 0 by intro hh;simp [hh] at hy) hr
  have hb : J D P H=B*G := by
    have h := congrArg (fun p : N => derivative p) hr
    simp only [derivative_mul,derivative_X,derivative_add,derivative_one,add_zero,
      one_mul,mul_one,hgl] at h
    rw [show B=(X+1)*L-V from rfl,sub_mul,← hv,W,J,show H=(X+1)^e from rfl]
    linear_combination h
  have hz : X*derivative G*A=Z*G := by
    have h := congrArg (fun p : N => derivative p) hsg
    rw [derivative_mul,hgl] at h
    dsimp [Z,A]
    rw [hm] at h ⊢
    linear_combination -(X+1)*h
  have hs' : M ≠ 0 := by intro eh;simp [hm,eh] at hs
  have hdeg : S.natDegree = 1 + M.natDegree := by
    rw [hm,natDegree_mul X_ne_zero hs',natDegree_X]
  have ha' : A.natDegree ≤ P.roots.toFinset.card := by
    apply natDegree_mul_le.trans
    omega
  have hv' : V.natDegree ≤ P.roots.toFinset.card :=
    (natDegree_C_mul_le _ _).trans hsd.le
  have hb' : B.natDegree ≤ P.roots.toFinset.card := by
    apply (natDegree_sub_le _ _).trans
    apply max_le _ hv'
    apply natDegree_mul_le.trans
    have h : (derivative P).natDegree=P.natDegree-1 := natDegree_derivative P
    rw [hgl,natDegree_mul hg hl,hsg,natDegree_mul hs hg] at h
    omega
  have hz' : Z.natDegree ≤ P.roots.toFinset.card := by
    by_cases hz0 : Z=0
    · simp [hz0]
    have hz1 := natDegree_mul_le (p:=X * derivative G) (q:=A)
    rw [hz,natDegree_mul hz0 hg] at hz1
    have hz2 := x_deriv_le G
    omega
  exact ⟨⟨G,A,B,V,Z,hg0,ha,hb,hv,hz,ha',hb',hv',hz'⟩⟩

#print axioms split_root
#print axioms reduction
end LongJump.Cert
