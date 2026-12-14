import FiveHom

/-! Finite density transfer by repeated common neighborhoods. -/
namespace TightTuran.Five
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {α β V : Type}

def mass (l : List α) (f : α → Nat) : Nat := (l.map f).sum
noncomputable def signal (P : Prop) : Nat := by classical exact if P then 1 else 0
noncomputable def pick (l : List α) (P : α → Prop) : List α := by
  classical exact l.filter (fun a => decide (P a))

theorem mass_nil (f : α → Nat) : mass [] f = 0 := rfl
theorem mass_cons (l : List α) (a : α) (f : α → Nat) :
    mass (a::l) f = f a + mass l f := by simp [mass]

theorem mass_const (l : List α) (n : Nat) : mass l (fun _ => n) = l.length * n := by
  induction l with
  | nil => simp [mass]
  | cons a l ih => rw [mass_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem mass_add (l : List α) (f g : α → Nat) :
    mass l (fun a => f a + g a) = mass l f + mass l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [mass_cons,mass_cons,mass_cons,ih]; omega

theorem mass_scale (l : List α) (c : Nat) (f : α → Nat) :
    mass l (fun a => c * f a) = c * mass l f := by
  induction l with
  | nil => simp [mass]
  | cons a l ih => rw [mass_cons,mass_cons,ih,Nat.mul_add]

theorem mass_right (l : List α) (c : Nat) (f : α → Nat) :
    mass l (fun a => f a * c) = mass l f * c := by
  rw [Nat.mul_comm _ c,←mass_scale]
  exact congrArg (mass l) (funext fun i => Nat.mul_comm _ _)

theorem mass_mono {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) :
    mass l f ≤ mass l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [mass_cons,mass_cons]
    exact Nat.add_le_add (h a (.head _)) (ih fun b hb => h b (.tail _ hb))

theorem mass_eq {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a = g a) :
    mass l f = mass l g := congrArg List.sum (List.map_congr_left h)

theorem mass_comm (l : List α) (r : List β) (f : α → β → Nat) :
    mass l (fun a => mass r (f a)) = mass r (fun b => mass l (fun a => f a b)) := by
  induction l with
  | nil => simp only [mass_nil,mass_const,Nat.mul_zero]
  | cons a l ih =>
    simp only [mass_cons,mass_add,ih]

theorem mass_int (l : List α) (f : α → Nat) :
    (mass l f : Int) = total l (fun a => (f a : Int)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [mass_cons, Int.natCast_add,ih]
    rfl

theorem signal_yes {P : Prop} (h : P) : signal P = 1 := by simp [signal,h]
theorem signal_no {P : Prop} (h : ¬P) : signal P = 0 := by simp [signal,h]
theorem signal_bound (P : Prop) : signal P ≤ 1 := by unfold signal; split <;> decide

theorem pick_mem {l : List α} {P : α → Prop} {a : α} :
    a ∈ pick l P ↔ a ∈ l ∧ P a := by simp [pick]

theorem pick_size (l : List α) (P : α → Prop) :
    (pick l P).length = mass l (fun a => signal (P a)) := by
  induction l with
  | nil => simp [pick,mass]
  | cons a l ih =>
    rw [mass_cons,← ih]
    by_cases h : P a <;> simp [pick,signal,h,Nat.add_comm]

theorem pick_le (l : List α) (P : α → Prop) : (pick l P).length ≤ l.length :=
  List.length_filter_le _ _

theorem mass_push (l : List α) (P : α → Prop) {f : α → Nat} {b : Nat}
    (h : ∀ i ∈ l, P i → b ≤ f i) :
    b*(pick l P).length ≤ mass l f := by
  rw [pick_size,←mass_scale]
  apply mass_mono
  intro i hi
  by_cases e : P i
  · rw [signal_yes e,Nat.mul_one]; exact h i hi e
  · rw [signal_no e,Nat.mul_zero]; exact Nat.zero_le _

theorem loss (l s : List α) (p : α → Prop) (hl : l.Nodup) :
    (pick l p).length ≤ (pick l (fun a => a ∉ s ∧ p a)).length + s.length := by
  have hsub : pick l (fun a => a ∈ s ∧ p a) ⊆ s :=
    fun {_} h => (pick_mem.mp h).2.1
  have hn : (pick l (fun a => a ∈ s ∧ p a)).Nodup := List.filter_sublist.nodup hl
  have bound := hn.length_le_of_subset hsub
  apply Nat.le_trans _ (Nat.add_le_add_left bound _)
  rw [pick_size,pick_size,pick_size,←mass_add]
  apply mass_mono
  intro a _
  by_cases h : a ∈ s
  · have e : (a ∈ s ∧ p a) = p a := propext (and_iff_right h)
    rw [e]; omega
  · have e : (a ∉ s ∧ p a) = p a := propext (and_iff_right h)
    rw [e]; omega

theorem high_value {l : List α} {f : α → Nat} {q : Nat} (hl : 0 < l.length)
    (h : l.length * q ≤ mass l f) : ∃ a ∈ l, q ≤ f a := by
  by_cases he : ∃ a ∈ l, q ≤ f a
  · exact he
  · have hh : ∀ a ∈ l, f a + 1 ≤ q := by
      intro a ha
      have h0 : ¬q ≤ f a := fun hq => he ⟨a,ha,hq⟩
      omega
    have t := mass_mono (f:=fun a => f a + 1) (g:=fun _ => q) hh
    rw [mass_add,mass_const,mass_const,Nat.mul_one] at t
    omega

/-- Nonempty sections with inverse density at most twice that of the whole. -/
theorem good_sections (l : List α) (r : List β) (p : α → β → Prop) (c : Nat)
    (hl : 0 < l.length)
    (h : l.length * r.length ≤ c * mass r (fun b => (pick l (fun a => p a b)).length)) :
    r.length ≤ 2*c*(pick r (fun b => l.length ≤ 2*c*(pick l (fun a => p a b)).length)).length := by
  let d := fun b => (pick l (fun a => p a b)).length
  let good := fun b => l.length ≤ 2*c*d b
  have h1 : ∀ b ∈ r, 2*c*d b ≤ l.length + 2*c*l.length * signal (good b) := by
    intro b _
    by_cases hg : good b
    · rw [signal_yes hg,Nat.mul_one]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (pick_le _ _)) (Nat.le_add_left _ _)
    · rw [signal_no hg,Nat.mul_zero,Nat.add_zero]
      exact Nat.le_of_not_ge hg
  have h2 := mass_mono (l:=r) (f:=fun b => 2*c*d b)
    (g:=fun b => l.length + 2*c*l.length * signal (good b)) h1
  rw [mass_scale,mass_add,mass_const,mass_scale,←pick_size] at h2
  change l.length * r.length ≤ c * mass r d at h
  change r.length ≤ 2*c*(pick r good).length
  apply Nat.le_of_mul_le_mul_left _ hl
  have h3 := Nat.mul_le_mul_left 2 h
  rw [←Nat.mul_assoc 2 c] at h3
  rw [Nat.mul_comm r.length l.length, Nat.mul_comm (2*c) l.length,
    Nat.mul_assoc l.length (2*c)] at h2
  omega

theorem greening (l : List α) (u : List β) (p : α → β → Prop) (c L : Nat)
    (hl : 0 < l.length) (hd : l.Nodup) (hn : 4*c*L ≤ l.length)
    (hu : 0 < u.length)
    (hg : ∀ b ∈ u, l.length ≤ 2*c*(pick l (fun a => p a b)).length) :
    ∀ k ≤ L, ∃ s : List α, ∃ v : List β, s ⊆ l ∧ s.Nodup ∧ s.length = k ∧
      v.Sublist u ∧ u.length ≤ (4*c)^k * v.length ∧ ∀ b ∈ v, ∀ a ∈ s, p a b := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[],u,List.nil_subset _,by simp,rfl,List.Sublist.refl _,
      by simp,fun _ _ _ h => False.elim (List.not_mem_nil h)⟩
  | succ k ih =>
    intro hk
    obtain ⟨s,v,hs,hd',hsz,hv,hvsz,hp⟩ := ih (by omega)
    let f := fun a b => a ∉ s ∧ p a b
    let g := fun a => pick v (f a)
    have plenty : ∀ b ∈ v, l.length ≤ 4*c*(pick l (fun a => f a b)).length := by
      intro b hb
      have h0 := hg b (hv.subset hb)
      have h1 := Nat.mul_le_mul_left (2*c) (loss l s (fun a => p a b) hd)
      rw [Nat.mul_add,hsz] at h1
      have h2 := Nat.le_trans (Nat.mul_le_mul_left (4*c) (show k ≤ L by omega)) hn
      change l.length ≤ 4*c*(pick l (fun a => a ∉ s ∧ p a b)).length
      rw [Nat.mul_assoc 4]
      rw [Nat.mul_assoc 2] at h0
      rw [Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.mul_assoc 2] at h1
      rw [Nat.mul_assoc 4] at h2
      omega
    have hal : l.length*v.length ≤ mass l (fun a => 4*c*(g a).length) := by
      have ht := mass_mono (l:=v) (f:=fun _ => l.length)
        (g:=fun b => 4*c*(pick l (fun a => f a b)).length) plenty
      rw [mass_const,Nat.mul_comm,mass_scale] at ht
      simp only [g,pick_size,mass_scale] at ht ⊢
      rw [mass_comm l v (fun a b => signal (f a b))]
      exact ht
    obtain ⟨a,ha,ha'⟩ := high_value hl hal
    have hau : a ∉ s := by
      intro he
      have : g a = [] := by simp [g,pick,f,he]
      rw [this,List.length_nil,Nat.mul_zero] at ha'
      rw [show v.length = 0 by omega,Nat.mul_zero] at hvsz
      omega
    exact ⟨a::s,g a,List.cons_subset.mpr ⟨ha,hs⟩,
      List.nodup_cons.mpr ⟨hau,hd'⟩,by simp [hsz],List.filter_sublist.trans hv,
      by rw [Nat.pow_succ,Nat.mul_assoc]; exact Nat.le_trans hvsz (Nat.mul_le_mul_left _ ha'),
      by
        intro b hb x hx
        obtain ⟨hb,_,hpb⟩ := pick_mem.mp hb
        rcases List.mem_cons.mp hx with rfl|h
        · exact hpb
        · exact hp b hb x h⟩


def pre (a : α) (v : Nat → α) : Nat → α
  | 0 => a
  | i+1 => v i

def cube (l : List α) (d : α) : Nat → List (Nat → α)
  | 0 => [fun _ => d]
  | m+1 => l.flatMap (fun a => (cube l d m).map (pre a))

theorem mass_append (l r : List α) (f : α → Nat) :
    mass (l++r) f = mass l f + mass r f := by simp [mass]

theorem mass_bind (l : List α) (r : α → List β) (f : β → Nat) :
    mass (l.flatMap r) f = mass l (fun a => mass (r a) f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,mass_append,ih,mass_cons]

theorem mass_cube_succ (l : List α) (d : α) (m : Nat) (f : (Nat → α) → Nat) :
    mass (cube l d (m+1)) f = mass l (fun a => mass (cube l d m) (fun w => f (pre a w))) := by
  rw [cube,mass_bind]
  apply mass_eq
  intro a _
  simp [mass, Function.comp_def]

theorem cube_size (l : List α) (d : α) (m : Nat) :
    (cube l d m).length = l.length^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he := mass_cube_succ l d m (fun _ => 1)
    simp only [mass_const,Nat.mul_one,ih] at he
    rw [he,Nat.pow_succ,Nat.mul_comm]

theorem cube_mem {l : List α} {d : α} {m : Nat} {w : Nat → α} :
    w ∈ cube l d m ↔ (∀ i < m, w i ∈ l) ∧ (∀ i ≥ m, w i = d) := by
  induction m generalizing w with
  | zero =>
    simp only [cube,List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ _ => rfl⟩
    · rintro ⟨_,h⟩; exact funext fun i => h i (Nat.zero_le _)
  | succ m ih =>
    simp only [cube,List.mem_flatMap,List.mem_map,ih]
    constructor
    · rintro ⟨a,ha,u,⟨hu,ht⟩,rfl⟩
      constructor
      · intro i hi
        cases i with
        | zero => exact ha
        | succ i => exact hu i (by omega)
      · intro i hi
        cases i with
        | zero => omega
        | succ i => exact ht i (by omega)
    · rintro ⟨ha,ht⟩
      refine ⟨w 0,ha 0 (by omega),fun i => w (i+1),⟨fun i hi => ha _ (by omega),
        fun i hi => ht _ (by omega)⟩,?_⟩
      funext i; cases i <;> rfl

theorem pick_dense {r u : List α} (hu : u.Sublist r) (p : α → Prop) (h : ∀ i ∈ u, p i) :
    u.length ≤ (pick r p).length := by
  classical
  have he : pick u p = u := by
    apply List.filter_eq_self.mpr
    intro i hi
    exact decide_eq_true (h i hi)
  have le : (pick u p).length ≤ (pick r p).length := (hu.filter _).length_le
  rwa [he] at le

/-- Explicit, deliberately inefficient threshold for a complete box of side L. -/
def boxSize (L : Nat) : Nat → Nat → Nat
  | _, 0 => 1
  | c, m+1 => max (4*c*L) (boxSize L (2*c*(4*c)^L) m)

theorem dense_box (l : List α) (d : α) (L : Nat) (hl : 0 < l.length) (hd : l.Nodup) :
    ∀ (m c : Nat) (p : (Nat → α) → Prop), boxSize L c m ≤ l.length →
      l.length^m ≤ c * (pick (cube l d m) p).length →
      ∃ t : Nat → List α, (∀ i < m, t i ⊆ l ∧ (t i).Nodup ∧ (t i).length = L) ∧
        ∀ w : Nat → α, (∀ i < m, w i ∈ t i) → (∀ i ≥ m, w i = d) → p w := by
  intro m
  induction m with
  | zero =>
    intro c p _ h
    refine ⟨fun _ => [],fun i hi => False.elim (Nat.not_lt_zero _ hi),?_⟩
    intro w _ ht
    have hw : w = fun _ => d := funext fun i => ht i (Nat.zero_le _)
    rw [hw]
    by_cases hp : p (fun _ => d)
    · exact hp
    · simp [cube,pick,hp] at h
  | succ m ih =>
    intro c p hn h
    rw [boxSize,Nat.max_le] at hn
    let r := cube l d m
    let q := fun a w => p (pre a w)
    let good := fun b => l.length ≤ 2*c*(pick l (fun a => q a b)).length
    let u := pick r good
    have hm : l.length*r.length ≤ c * mass r (fun b => (pick l (fun a => q a b)).length) := by
      rw [Nat.pow_succ,Nat.mul_comm,pick_size,mass_cube_succ,
        mass_comm l (cube l d m) (fun a w => signal (p (pre a w)))] at h
      simp only [r,q,cube_size,pick_size]
      exact h
    have hi : r.length ≤ 2*c*u.length := good_sections l r q c hl hm
    have hup : 0 < u.length := by
      have hp : 0 < r.length := by unfold r; rw [cube_size]; exact Nat.pow_pos hl
      by_cases he : u.length = 0
      · rw [he,Nat.mul_zero] at hi; omega
      · omega
    obtain ⟨s,v,hs,hsd,hsz,hv,hvsz,hall⟩ :=
      greening l u q c L hl hd hn.1 hup (fun _ h => (pick_mem.mp h).2) L (Nat.le_refl L)
    let p' := fun b => ∀ a ∈ s, q a b
    have hvp : v.length ≤ (pick r p').length :=
      pick_dense (hv.trans List.filter_sublist) p' hall
    have h' : l.length^m ≤ 2*c*(4*c)^L*(pick (cube l d m) p').length := by
      rw [Nat.mul_assoc (2*c),←cube_size l d m]
      exact Nat.le_trans hi (Nat.mul_le_mul_left _
        (Nat.le_trans hvsz (Nat.mul_le_mul_left _ hvp)))
    obtain ⟨t,ht,hbox⟩ := ih _ p' hn.2 h'
    refine ⟨pre s t,?_,?_⟩
    · intro i h
      cases i with
      | zero => exact ⟨hs,hsd,hsz⟩
      | succ i => exact ht i (by omega)
    · intro w hw hd'
      have h0 : w 0 ∈ s := hw 0 (by omega)
      have h1 := hbox (fun i => w (i+1)) (fun i h => hw _ (by omega))
        (fun i h => hd' _ (by omega)) (w 0) h0
      have he : pre (w 0) (fun i => w (i+1)) = w := by funext i; cases i <;> rfl
      unfold q at h1
      rwa [he] at h1

#print axioms dense_box

end TightTuran.Five
