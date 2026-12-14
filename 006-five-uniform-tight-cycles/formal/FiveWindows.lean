import Init

/-! Five-letter windows, closed walks and short-exchange obstructions. -/

namespace TightTuran.Five

abbrev Window (V : Type) := Fin 5 → V
abbrev Host (V : Type) := Window V → Prop

variable {V : Type} {H : Host V} {x y z : Window V} {n m : Nat}

def rotate (x : Window V) : Window V := fun i => x ⟨(i.val + 1) % 5, by omega⟩
def Rotates (H : Host V) := ∀ x, H x → H (rotate x)
def Shift (x y : Window V) := ∀ i : Fin 4, x i.succ = y i.castSucc

/-- A path of n shifts. Both terminal windows are legal. -/
inductive Path (H : Host V) : Nat → Window V → Window V → Prop where
  | nil {x : Window V} (hx : H x) : Path H 0 x x
  | push {n : Nat} {x y z : Window V} (p : Path H n x y) (s : Shift y z) (hz : H z) : Path H (n+1) x z

def Closed (H : Host V) (n : Nat) := ∃ x, Path H n x x
def HasEdge (H : Host V) := ∃ x, H x

theorem Path.start (p : Path H n x y) : H x := by
  induction p with
  | nil h => exact h
  | push _ _ _ h => exact h

theorem Path.trans (p : Path H n x y) (q : Path H m y z) : Path H (n+m) x z := by
  induction q with
  | nil => exact p
  | push _ s hz ih => exact .push (ih p) s hz

theorem shift_rotate (x : Window V) : Shift x (rotate x) := by
  intro i
  apply congrArg x
  apply Fin.ext
  simp [Nat.mod_eq_of_lt (show i.val+1 < 5 by omega)]

/-- A cyclic word is permitted to repeat letters. -/
def Word (H : Host V) (n : Nat) :=
  ∃ v : Nat → V, (∀ i, v (i+n) = v i) ∧ (∀ i, H (fun j => v (i+j.val)))

theorem word_closed (p : Word H n) : Closed H n := by
  obtain ⟨v,period,legal⟩ := p
  let win : Nat → Window V := fun i j => v (i+j.val)
  have step : ∀ i, Shift (win i) (win (i+1)) := by
    intro i j
    show v (i+(j.val+1)) = v (i+1+j.val)
    have h : i+(j.val+1) = i+1+j.val := by omega
    rw [h]
  have p : ∀ i, Path H i (win 0) (win i) := by
    intro i
    induction i with
    | zero => exact .nil (legal 0)
    | succ i ih => exact .push ih (step i) (legal _)
  have endeq : win n = win 0 := by
    funext j
    show v (n+j.val) = v (0+j.val)
    rw [Nat.zero_add,Nat.add_comm,period]
  have q := p n
  rw [endeq] at q
  exact ⟨_,q⟩


/-- A finite path can be indexed without changing its initial or terminal window. -/
theorem Path.trace (p : Path H n x y) : ∃ f : Nat → Window V,
    f 0 = x ∧ f n = y ∧ (∀ i, i ≤ n → H (f i)) ∧
    (∀ i, i < n → Shift (f i) (f (i+1))) := by
  induction p with
  | nil h => exact ⟨fun _ => _,rfl,rfl,fun _ _ => h,fun _ hi => by omega⟩
  | @push n x y z p s hz ih =>
    obtain ⟨f,h0,hn,he,hs⟩ := ih
    let g := fun i => if i = n+1 then z else f i
    refine ⟨g,by simp [g,h0],by simp [g],?_,?_⟩
    · intro i hi
      unfold g
      split
      · exact hz
      · exact he i (by omega)
    · intro i hi
      by_cases q : i=n
      · subst i
        simpa [g,hn] using s
      · simpa [g,show i≠n+1 by omega,q] using hs i (by omega)

/-- Cyclic closure is equivalent to the repeated-letter homomorphism problem. -/
theorem closed_word (hn : 0 < n) (p : Closed H n) : Word H n := by
  obtain ⟨x,p⟩ := p
  obtain ⟨f,h0,hnx,he,hs⟩ := p.trace
  let g := fun i => f (i%n)
  have gs : ∀ i, Shift (g i) (g (i+1)) := by
    intro i
    have hi := Nat.mod_lt i hn
    have eq : g (i+1) = f (i%n+1) := by
      unfold g
      rw [← Nat.mod_add_mod i n 1]
      by_cases hi' : i%n+1=n
      · rw [hi',Nat.mod_self,h0,hnx]
      · rw [Nat.mod_eq_of_lt (by omega)]
    rw [eq]
    exact hs _ hi
  refine ⟨fun i => g i 0, ?_, ?_⟩
  · intro i; simp [g]
  · have gl : ∀ j, ∀ hj : j < 5, ∀ i, g (i+j) 0 = g i ⟨j,hj⟩ := by
      intro j
      induction j with
      | zero => intro _ i; rfl
      | succ j ih =>
        intro hj i
        have h : j < 4 := by omega
        rw [show i+(j+1) = i+1+j by omega, ih (by omega)]
        exact (gs i ⟨j,h⟩).symm
    intro i
    have h : (fun j : Fin 5 => g (i+j.val) 0) = g i :=
      funext fun j => gl j.val j.isLt i
    rw [h]
    exact he _ (Nat.le_of_lt (Nat.mod_lt i hn))

def Hom (H : Host V) (n : Nat) (hn : 0 < n) : Prop :=
  ∃ v : Fin n → V, ∀ i : Fin n, H (fun j => v ⟨(i.val+j.val)%n, Nat.mod_lt _ hn⟩)

theorem hom_iff_word (hn : 0 < n) : Hom H n hn ↔ Word H n := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun i => v ⟨i%n,Nat.mod_lt i hn⟩,?_,?_⟩
    · intro i; simp
    · intro i
      have eq : (fun j : Fin 5 => v ⟨(i+j.val)%n,Nat.mod_lt _ hn⟩) =
          fun j : Fin 5 => v ⟨((i%n)+j.val)%n,Nat.mod_lt _ hn⟩ := by
        funext j
        apply congrArg v
        exact Fin.ext (Nat.mod_add_mod _ _ _).symm
      rw [eq]
      exact hv ⟨i%n,Nat.mod_lt i hn⟩
  · rintro ⟨v,per,hv⟩
    have vmod : ∀ t, v (t%n) = v t := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        by_cases ht : t < n
        · rw [Nat.mod_eq_of_lt ht]
        · let k := t-n
          have he : k+n=t := Nat.sub_add_cancel (by omega)
          have hk := ih k (by omega)
          have hpk := per k
          rw [he] at hpk
          rw [show t%n=k%n by exact he ▸ Nat.add_mod_right k n,hk,hpk]
    refine ⟨fun i => v i.val,?_⟩
    intro i
    simpa only [vmod] using hv i.val

theorem hom_iff_closed (hn : 0 < n) : Hom H n hn ↔ Closed H n :=
  (hom_iff_word hn).trans ⟨word_closed, closed_word hn⟩



abbrev Slot := Fin 5
def Inj (p : Slot → Slot) := ∀ i j, p i = p j → i = j
def Symmetric (H : Host V) := ∀ x, H x → ∀ p, Inj p → H (x ∘ p)
def spin (t : Nat) (i : Slot) : Slot := ⟨(i.val+t)%5,by omega⟩
def turn (x : Window V) (t : Nat) := x ∘ spin t

theorem spin_inj (t : Nat) : Inj (spin t) := by
  intro i j h
  have e := congrArg Fin.val h
  simp only [spin] at e
  have aux : ∀ k i j : Slot, (i.val+k.val)%5 = (j.val+k.val)%5 → i=j := by decide +kernel
  exact aux ⟨t%5,by omega⟩ i j (by simpa [Nat.add_mod_mod] using e)

theorem turn_zero (x : Window V) : turn x 0 = x := by
  funext i
  apply congrArg x
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem turn_five (x : Window V) : turn x 5 = x := by
  funext i
  apply congrArg x
  apply Fin.ext
  exact (Nat.add_mod_right i.val 5).trans (Nat.mod_eq_of_lt i.isLt)

theorem spin_step (t : Nat) (i : Fin 4) :
    spin t i.succ = spin (t+1) i.castSucc := by
  apply Fin.ext
  simp [spin,Nat.add_comm,Nat.add_left_comm]

theorem turn_path (hs : Symmetric H) (hx : H x) (t : Nat) :
    Path H t x (turn x t) := by
  induction t with
  | zero => rw [turn_zero]; exact .nil hx
  | succ t ih =>
    exact .push ih (fun i => congrArg x (spin_step t i)) (hs _ hx _ (spin_inj _))

def One (x y : Window V) : Prop := ∃ d : Slot, ∀ i, i ≠ d → x i = y i

theorem single (hs : Symmetric H) (hx : H x) (hy : H y) (h : One x y) :
    Path H 5 x y := by
  obtain ⟨d,h⟩ := h
  let w : Nat → Window V := fun t => if t ≤ d.val then turn x t else turn y t
  have hw : ∀ t, H (w t) := by
    intro t; unfold w; split
    · exact hs _ hx _ (spin_inj _)
    · exact hs _ hy _ (spin_inj _)
  have step : ∀ t, Shift (w t) (w (t+1)) := by
    intro t i
    unfold w
    split <;> split
    · exact congrArg x (spin_step t i)
    · change x (spin t i.succ) = y (spin (t+1) i.castSucc)
      rw [← spin_step]
      apply h
      intro e
      have e' := congrArg Fin.val e
      simp only [spin, Fin.val_succ] at e'
      omega
    · omega
    · exact congrArg y (spin_step t i)
  have walk : ∀ t, Path H t x (w t) := by
    intro t
    induction t with
    | zero => simp [w,turn_zero]; exact .nil hx
    | succ t ih => exact .push ih (step _) (hw _)
  simpa [w,show ¬(5 ≤ d.val) by omega,turn_five] using walk 5

theorem One.flip (h : One x y) : One y x := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun i hi => (hd i hi).symm⟩

theorem One.index (h : One x y) (p : Slot → Slot) (hp : Inj p) : One (x ∘ p) (y ∘ p) := by
  obtain ⟨d,hd⟩ := h
  by_cases he : ∃ i, p i = d
  · obtain ⟨j,rfl⟩ := he
    exact ⟨j,fun i hi => hd _ (fun h => hi (hp i j h))⟩
  · exact ⟨0,fun i _ => hd _ (fun h => he ⟨i,h⟩)⟩

def Acts (H : Host V) (t : Nat) (x y : Window V) :=
  ∀ p, Inj p → Path H t (x ∘ p) (y ∘ p)

theorem Acts.trans (h : Acts H n x y) (j : Acts H m y z) : Acts H (n+m) x z :=
  fun p hp => (h p hp).trans (j p hp)

theorem Acts.index (a : Acts H n x y) {p : Slot → Slot} (hp : Inj p) :
    Acts H n (x ∘ p) (y ∘ p) :=
  fun q hq => a (p ∘ q) (fun i j h => hq i j (hp _ _ h))

theorem actor (hs : Symmetric H) (hx : H x) (hy : H y) (h : One x y) :
    Acts H 5 x y := fun p hp =>
  single hs (hs _ hx _ hp) (hs _ hy _ hp) (h.index p hp)

def swap (i j u : Slot) := if u = i then j else if u = j then i else u

theorem swap_inj (i j : Slot) : Inj (swap i j) := by
  exact (show ∀ a b u v : Slot, swap a b u = swap a b v → u = v by decide +kernel) i j

def replace (x : Window V) (i : Slot) (v : V) : Window V :=
  fun u => if u = i then v else x u

theorem One.replaced (x : Window V) (i : Slot) (v : V) : One x (replace x i v) :=
  ⟨i,fun j h => by simp [replace,h]⟩

def Adj (H : Host V) (x : Window V) (i j : Slot) :=
  Acts H 25 x (x ∘ swap i j)

theorem triangle (hs : Symmetric H) (hx : H x) (hy : H y) (h : One x y)
    {i j : Slot} {v : V} (hi : H (replace y i v)) (hj : H (replace y j v)) :
    Adj H x i j := by
  have hmid : One (replace y i v) (replace y j v ∘ swap i j) := by
    refine ⟨j,?_⟩
    intro u hu
    by_cases e : u=i
    · subst u; simp [replace,swap]
    · simp [replace,swap,e,hu]
  have s1 := actor hs hx hy h
  have s2 := actor hs hy hi (One.replaced y i v)
  have s3 := actor hs hi (hs _ hj _ (swap_inj i j)) hmid
  have s4 := (actor hs hj hy (One.replaced y j v).flip).index (swap_inj i j)
  have s5 := (actor hs hy hx h.flip).index (swap_inj i j)
  exact (((s1.trans s2).trans s3).trans s4).trans s5


theorem swap_sym (i j : Slot) : swap i j = swap j i := by
  funext u
  exact (show ∀ a b v : Slot, swap a b v = swap b a v by decide +kernel) i j u

theorem inj_comp {a b : Slot → Slot} (ha : Inj a) (hb : Inj b) : Inj (a ∘ b) :=
  fun i j h => hb i j (ha _ _ h)

def mulSlot (k : Slot) (i : Slot) : Slot := ⟨(i.val*k.val)%5,by omega⟩

theorem compensate {r : Slot} (hr : r.val ≠ 0) :
    ∃ k : Slot, Inj (mulSlot k) ∧ ∀ i, mulSlot k (spin r.val i) = spin 1 (mulSlot k i) := by
  exact (show ∀ r : Slot, r.val ≠ 0 →
      ∃ k : Slot, (∀ i j : Slot, mulSlot k i = mulSlot k j → i = j) ∧
        ∀ i, mulSlot k (spin r.val i) = spin 1 (mulSlot k i) by decide +kernel) r hr

abbrev Flip := Slot × Slot

def exchange (p : Flip) := swap p.1 p.2

def four (a b c d : Flip) : Slot → Slot :=
  exchange d ∘ exchange c ∘ exchange b ∘ exchange a

theorem rotate_to_close (hs : Symmetric H) {L : Nat}
    (hl : 100 ≤ L) (h5 : L%5 ≠ 0) {ρ q : Slot → Slot} (hq : Inj q)
    (hρ : ∀ i, ρ (q (spin 1 i)) = q i)
    (p : Acts H 100 x (x ∘ ρ)) : Closed H L := by
  let r : Slot := ⟨L%5,by omega⟩
  obtain ⟨k,hk,he⟩ := compensate (r:=r) h5
  let a := q ∘ mulSlot k
  have pv := p a (inj_comp hq hk)
  have hy : H ((x ∘ ρ) ∘ a) := by
    cases pv with
    | push _ _ hz => exact hz
  have last : turn ((x ∘ ρ) ∘ a) (L-100) = x ∘ a := by
    funext i
    have m : spin (L-100) i = spin r.val i := by
      apply Fin.ext
      simp only [spin,r]
      omega
    change x (ρ (q (mulSlot k (spin (L-100) i)))) = x (q (mulSlot k i))
    rw [m,he,hρ]
  have pp := pv.trans (turn_path hs hy (L-100))
  rw [last, Nat.add_sub_of_le hl] at pp
  exact ⟨_,pp⟩

theorem four_closed (hs : Symmetric H) {L : Nat}
    (hl : 100 ≤ L) (h5 : L%5 ≠ 0) {a b c d : Flip}
    (ha : Adj H x a.1 a.2) (hb : Adj H x b.1 b.2)
    (hc : Adj H x c.1 c.2) (hd : Adj H x d.1 d.2)
    {q : Slot → Slot} (hq : Inj q) (hρ : ∀ i, four a b c d (q (spin 1 i)) = q i) :
    Closed H L := by
  have ea := swap_inj a.1 a.2
  have eb := inj_comp (swap_inj b.1 b.2) ea
  have ec := inj_comp (swap_inj c.1 c.2) eb
  unfold Adj at ha hb hc hd
  exact rotate_to_close hs hl h5 hq hρ
    (((ha.trans (hb.index ea)).trans (hc.index eb)).trans (hd.index ec))

#print axioms triangle
#print axioms four_closed
end TightTuran.Five
