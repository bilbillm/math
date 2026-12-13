import RFCount

/-!
# A free Euler string for every critical multiplicity
Distinct critical points need not have distinct images. Select the largest
operator degree and, at equal degree, the largest local pole order.
-/
noncomputable section
namespace LongJump.RF
open Polynomial Place
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def pole (a : ℂ) (j : ℕ) : V := (t-cc a)⁻¹^(j+1)

lemma pole_here (a : ℂ) (j : ℕ) : (pt a).Exact (-((j+1:ℕ):ℤ)) (pole a j) := by
  have h := ((Exact.one (pt a)).div (Exact.coord (pt a))).pow (j+1)
  simpa only [zero_sub,one_div,pt_z,mul_neg,mul_one,pole] using h

lemma pole_away {a b : ℂ} (hab : a ≠ b) (j : ℕ) :
    (pt a).Exact 0 (pole b j) := by
  have h : (pt a).Exact 0 (t-cc b) :=
    (lead_zero.mpr ((Germ.coord (pt a)).sub (Germ.const _ b))).exact_ (sub_ne_zero.mpr hab)
  simpa [pole] using ((Exact.one (pt a)).div h).pow (j+1)

lemma incongruent {j m : ℕ} (hj : j < m) (q n : ℕ) :
    ((q:ℤ)*(m+1:ℕ) + -((j+1:ℕ):ℤ)) - (n:ℤ)*(m+1:ℕ) ≠ 0 := by
  by_cases hn : q ≤ n
  · have e := mul_le_mul_of_nonneg_right (show (q:ℤ) ≤ n by omega)
      (show (0:ℤ) ≤ (m+1:ℕ) by omega)
    omega
  · have e := mul_le_mul_of_nonneg_right (show (n:ℤ)+1 ≤ q by omega)
      (show (0:ℤ) ≤ (m+1:ℕ) by omega)
    rw [add_mul,one_mul] at e
    omega

lemma order_gap {j k m n p : ℕ} (hk : k < m) (hn : p ≤ n)
    (h : p=n → k < j) (q : ℤ) :
    (q + -((j+1:ℕ):ℤ)) - (n:ℤ)*(m+1:ℕ) <
      (q + -((k+1:ℕ):ℤ)) - (p:ℤ)*(m+1:ℕ) := by
  rcases lt_or_eq_of_le hn with hp|hp
  · have e := mul_le_mul_of_nonneg_right (show (p:ℤ)+1 ≤ n by omega)
      (show (0:ℤ) ≤ (m+1:ℕ) by omega)
    rw [add_mul,one_mul] at e
    omega
  · subst p;omega

variable {ι : Type} [Fintype ι] {x f : V} {r h : ℕ}

lemma pick_dominant (c : ι → ℂ[X]) (j : ι → ℕ) (h : ∃ i, c i ≠ 0) :
    ∃ i, c i ≠ 0 ∧ (∀ y, c y ≠ 0 → (c y).natDegree ≤ (c i).natDegree) ∧
      (∀ y, c y ≠ 0 → (c y).natDegree=(c i).natDegree → j y ≤ j i) := by
  classical
  let S := Finset.univ.filter (fun i => c i ≠ 0)
  obtain ⟨k,hk⟩ := h
  have h0 : S.Nonempty := ⟨k,by simp [S,hk]⟩
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image S (fun i => (c i).natDegree) h0
  let T := S.filter (fun i => (c i).natDegree=(c u).natDegree)
  have ht : T.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨i,hi,hj⟩ := Finset.exists_max_image T j ht
  obtain ⟨his,he⟩ := Finset.mem_filter.mp hi
  refine ⟨i,(Finset.mem_filter.mp his).2,?_,?_⟩
  · intro y hy;rw [he];exact hm y (by simp [S,hy])
  · intro y hy hy';exact hj y (Finset.mem_filter.mpr ⟨by simp [S,hy],hy'.trans he⟩)

lemma free_poles (hx : diff x ≠ 0) (a : ι → ℂ) (m : ℂ → ℕ) (j : ι → ℕ)
    (hs : ∀ i, Site x (a i) (m (a i))) (hj : ∀ i, j i < m (a i))
    (hi : ∀ i y, a i = a y → j i = j y → i=y)
    {B : ℂ[X]} (hb : B ≠ 0) :
    FreeStrings x (fun i => aeval x B*pole (a i) (j i)) := by
  classical
  intro c he
  by_contra! hh
  obtain ⟨i,hc,hmax,htie⟩ := pick_dominant c j hh
  let s := hs i
  obtain ⟨b,_,hx'⟩ := s.hx
  let q := B.rootMultiplicity b
  let M := m (a i)
  let Q := (q:ℤ)*(M+1:ℕ)
  have ho : (pt (a i)).Exact Q (aeval x B) := pull_order hx' (shift_order hx' s.hd) hb
  let p := fun y => X^q*c y
  have hp (y : ι) (hy : c y ≠ 0) : (p y).natDegree = q+(c y).natDegree := by
    dsimp [p];rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hy,natDegree_X_pow]
  let v := fun y => op x (p y) (aeval x B * pole (a y) (j y))
  have hv : (∑ y, v y) ∈ Reg x := by
    have h0 := reg_op hx (X^q) he
    rw [map_sum] at h0
    simpa only [v,p,op_mul] using h0
  let z := (Q + -((j i + 1:ℕ):ℤ)) - ((p i).natDegree:ℤ)*(M+1:ℕ)
  have hmain : (pt (a i)).Exact z (v i) :=
    s.op_exact (ho.mul (pole_here _ _)) (incongruent (hj i) q)
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) hc)
  have hz : z < 0 := by
    have hle : (q:ℤ) ≤ (p i).natDegree := by rw [hp i hc];omega
    have hm := mul_le_mul_of_nonneg_right hle (show (0:ℤ) ≤ (M+1:ℕ) by omega)
    unfold z Q;omega
  have htail : (pt (a i)).Ge (z+1) (∑ y ∈ Finset.univ.erase i, v y) := by
    apply Ge.sum
    intro y hy
    have hne := (Finset.mem_erase.mp hy).1
    by_cases hcy : c y = 0
    · simp only [v,p,hcy,mul_zero,map_zero,LinearMap.zero_apply]
      exact Ge.zero _ _
    have hdeg : (p y).natDegree ≤ (p i).natDegree := by
      rw [hp y hcy,hp i hc];exact Nat.add_le_add_left (hmax y hcy) q
    by_cases ha : a i=a y
    · have hy' : j y < M := by dsimp [M];rw [ha];exact hj y
      have ht (hyc : (p y).natDegree=(p i).natDegree) : j y < j i := by
        rw [hp y hcy,hp i hc] at hyc
        have hle := htie y hcy (by omega)
        exact lt_of_le_of_ne hle (fun h => hne (hi y i ha.symm h))
      have hlt := order_gap hy' hdeg ht Q
      unfold v
      rw [← ha]
      exact (s.op_ge (ho.mul (pole_here (a i) (j y))).ge (le_refl (p y).natDegree)).mono hlt
    · have hf : (pt (a i)).Ge Q (aeval x B*pole (a y) (j y)) := by
        simpa only [add_zero] using (ho.mul (pole_away ha (j y))).ge
      apply (s.op_ge hf hdeg).mono
      dsimp [z,M]
      omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hv
  exact (hmain.add htail (by omega)).no_more (s.reg hv) hz

lemma free_extra (x f : V) (w : ι → V) (hw : FreeStrings x w) (b : ℂ)
    (hb : Site x b 0) (hf : (pt b).Exact (-1) f) (ho : ∀ i, (pt b).Ge 0 (w i)) :
    FreeStrings x (fun i : Option ι => i.elim f w) := by
  intro c he
  rw [Fintype.sum_option] at he
  change op x (c none) f + (∑ i, op x (c (some i)) (w i)) ∈ Reg x at he
  have he' := hb.reg he
  have ht : (pt b).Ge 0 (∑ i, op x (c (some i)) (w i)) :=
    Ge.sum (fun i _ => hb.op_reg (ho i) _)
  have hz : c none = 0 := by
    by_contra hc
    have h1 := hb.op_exact hf (fun n => by simp;omega) hc
    have h2 := he'.sub ht
    rw [add_sub_cancel_right] at h2
    exact h1.no_more h2 (by simp;omega)
  rw [hz,map_zero,LinearMap.zero_apply,zero_add] at he
  rintro (_|i)
  · exact hz
  exact hw (fun i => c (some i)) he i

abbrev Labels (S : Finset ℂ) (m : ℂ → ℕ) := Σ a : S, Fin (m a.val)

lemma labels_card (S : Finset ℂ) (m : ℂ → ℕ) :
    Fintype.card (Labels S m) = ∑ a ∈ S, m a := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Finset.sum_subtype S (fun _ => Iff.rfl) m).symm

lemma width_at_sites (hx : diff x ≠ 0) (hu : U x f=⊤) (he : Eqn x f r h)
    (S : Finset ℂ) (m : ℂ → ℕ) (hs : ∀ a ∈ S, Site x a (m a)) :
    (∑ a ∈ S, m a) ≤ r ∧
    ∀ b, b ∉ S → Site x b 0 → (pt b).Exact (-1) f → (∑ a ∈ S, m a)+1 ≤ r := by
  let a := fun i : Labels S m => i.1.val
  let j := fun i : Labels S m => i.2.val
  let v := fun i : Labels S m => some (pole (a i) (j i))
  have hi : ∀ i y, a i=a y → j i=j y → i=y := by
    rintro ⟨i,u⟩ ⟨y,w⟩ he hj
    have : i=y := Subtype.ext he
    subst y
    rw [show u=w from Fin.ext hj]
  have hf (B : ℂ[X]) (hb : B ≠ 0) : FreeStrings x (col x f B ∘ v) :=
    free_poles hx a m j (fun i => hs _ i.1.property) (fun i => i.2.isLt) hi hb
  constructor
  · rw [← labels_card]
    exact width_of_cyclic hx hu he v hf
  intro b hbs hb hp
  rw [← labels_card,← Fintype.card_option]
  apply width_of_cyclic hx hu he (fun i : Option (Labels S m) => i.elim none v)
  intro B hB
  have ho (i : Labels S m) : (pt b).Ge 0 ((col x f B ∘ v) i) := by
    have hbi : b ≠ a i := fun h => hbs (h.symm ▸ i.1.property)
    exact (hb.reg (show aeval x B ∈ Reg x from reg_iff.mpr ⟨B,rfl⟩)).mul
      (pole_away hbi (j i)).ge
  have eq : col x f B ∘ (fun i : Option (Labels S m) => i.elim none v) =
      fun i : Option (Labels S m) => i.elim f (col x f B ∘ v) := by
    funext i;cases i <;> rfl
  rw [eq]
  exact free_extra x f _ (hf B hB) b hb hp ho

#print axioms width_at_sites
end LongJump.RF
