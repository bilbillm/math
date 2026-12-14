import FiveBoxes

/-! Transfer each fixed repeated-label pattern to a genuine injective copy. -/
namespace TightTuran.Five
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {V : Type}

def SimpleHost (H : Host V) : Prop := ∀ x, H x → ∀ i j, x i = x j → i = j

def Emb (H : Host V) (L : Nat) (hl : 0 < L) : Prop :=
  ∃ v : Fin L → V, (∀ i j, v i = v j → i = j) ∧
    ∀ i : Fin L, H (fun j => v ⟨(i.val+j.val)%L, Nat.mod_lt _ hl⟩)

def Pattern (H : Host V) (L : Nat) (φ : Nat → Nat) (w : Nat → V) : Prop :=
  ∀ i : Fin L, H (fun j => w (φ ((i.val+j.val)%L)))

theorem distinct_choice (d : V) {L : Nat} (s : Nat → List V)
    (hs : ∀ i < L, (s i).Nodup ∧ (s i).length = L) :
    ∀ k ≤ L, ∃ v : Nat → V, (∀ i < k, v i ∈ s i) ∧
      ∀ i < k, ∀ j < k, v i = v j → i = j := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ => d,fun i hi => False.elim (Nat.not_lt_zero _ hi),
      fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ k ih =>
    intro hk
    obtain ⟨v,hv,hv'⟩ := ih (by omega)
    have hn := hs k (by omega)
    have ha : ∃ a ∈ s k, a ∉ (List.range k).map v := by
      by_cases h : ∃ a ∈ s k, a ∉ (List.range k).map v
      · exact h
      · have hsub : s k ⊆ (List.range k).map v := by
          intro a ha
          exact Classical.byContradiction (fun hn => h ⟨a,ha,hn⟩)
        have he := hn.1.length_le_of_subset hsub
        rw [hn.2,List.length_map,List.length_range] at he
        omega
    obtain ⟨a,ha,hn'⟩ := ha
    refine ⟨fun i => if i = k then a else v i,?_,?_⟩
    · intro i hi
      dsimp only
      split
      · next h => rw [h]; exact ha
      · exact hv i (by omega)
    · intro i hi j hj hij
      dsimp only at hij
      split at hij <;> split at hij
      · omega
      · exact False.elim (hn' (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),hij.symm⟩))
      · exact False.elim (hn' (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),hij⟩))
      · exact hv' i (by omega) j (by omega) hij

theorem extend_slot (d : V) {m : Nat} (t : Nat → List V)
    (ht : ∀ i < m, 0 < (t i).length)
    (x : Window Nat) (hx : ∀ j, x j < m) (hi : ∀ i j, x i = x j → i = j)
    (v : Window V) (hv : ∀ j, v j ∈ t (x j)) :
    ∃ w : Nat → V, (∀ i < m, w i ∈ t i) ∧ (∀ i ≥ m, w i = d) ∧
      ∀ j, w (x j) = v j := by
  classical
  have he : ∀ i < m, ∃ a ∈ t i, ∀ j, x j = i → a = v j := by
    intro i him
    by_cases h : ∃ j, x j = i
    · obtain ⟨k,rfl⟩ := h
      exact ⟨v k,hv k,fun j hj => congrArg v (hi k j hj.symm)⟩
    · obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos (ht i him)
      exact ⟨a,ha,fun j hj => False.elim (h ⟨j,hj⟩)⟩
  refine ⟨fun i => if h : i < m then Classical.choose (he i h) else d,?_,?_,?_⟩
  · intro i h; simp only [dite_eq_left h]; exact (Classical.choose_spec (he i h)).1
  · intro i h; simp only [dite_eq_right (Nat.not_lt_of_ge h)]
  · intro j; simp only [dite_eq_left (hx j)]; exact (Classical.choose_spec (he _ (hx j))).2 j rfl

theorem pattern_sparse {H : Host V} (hs : SimpleHost H) {L : Nat} (hl : 0 < L)
    (he : ¬Emb H L hl) (l : List V) (d : V) (hp : 0 < l.length) (hd : l.Nodup)
    (m c : Nat) (hn : boxSize L c m ≤ l.length) (φ : Nat → Nat)
    (hφ : ∀ i < L, φ i < m) :
    c*(pick (cube l d m) (Pattern H L φ)).length < l.length^m := by
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨t,ht,hbox⟩ := dense_box l d L hp hd m c (Pattern H L φ) hn h
  obtain ⟨v,hv,hi⟩ := distinct_choice d (L:=L) (fun i => t (φ i))
    (fun i h => (ht _ (hφ i h)).2) L (Nat.le_refl _)
  have ht' : ∀ i < m, 0 < (t i).length := by
    intro i h; rw [(ht i h).2.2]; exact hl
  have all : ∀ i < m, ∃ a, a ∈ t i := fun i h => List.exists_mem_of_length_pos (ht' i h)
  let w := fun i => if h : i < m then Classical.choose (all i h) else d
  have hw : Pattern H L φ w := hbox w
    (fun i h => by simp only [w,dite_eq_left h]; exact Classical.choose_spec (all i h))
    (fun i h => by simp only [w,dite_eq_right (Nat.not_lt_of_ge h)])
  apply he
  refine ⟨fun i => v i.val,fun i j h => Fin.ext (hi i i.isLt j j.isLt h),?_⟩
  intro i
  let idx := fun j : Slot => (i.val + j.val)%L
  let x := fun j => φ (idx j)
  have hi' : ∀ j k, x j = x k → j = k := fun j k h => hs _ (hw i) j k (congrArg w h)
  obtain ⟨y,hy,hy',hxy⟩ := extend_slot d t ht' x
    (fun j => hφ _ (Nat.mod_lt _ hl)) hi' (fun j => v (idx j))
    (fun j => hv _ (Nat.mod_lt _ hl))
  have hyh : H (fun j => y (x j)) := hbox y hy hy' i
  rw [show (fun j => y (x j)) = (fun j => v (idx j)) from funext hxy] at hyh
  exact hyh

def induced (H : Host V) (m : Nat) (w : Nat → V) : Host Nat :=
  fun x => (∀ j, x j < m) ∧ H (w ∘ x)

theorem induced_symm {H : Host V} (hs : Symmetric H) (m : Nat) (w : Nat → V) :
    Symmetric (induced H m w) := by
  intro x h p hp
  exact ⟨fun j => h.1 (p j),hs _ h.2 p hp⟩

theorem induced_pattern {H : Host V} {m L : Nat} (hl : 0 < L) {w : Nat → V}
    (h : Hom (induced H m w) L hl) :
    ∃ φ ∈ cube (List.range m) 0 L, Pattern H L φ w := by
  obtain ⟨v,hv⟩ := h
  let φ := fun i => if hi : i < L then v ⟨i,hi⟩ else 0
  refine ⟨φ,cube_mem.mpr ⟨?_,?_⟩,?_⟩
  · intro i hi
    have hv' := (hv ⟨i,hi⟩).1 0
    simp only [Fin.val_zero,Nat.add_zero,Nat.mod_eq_of_lt hi] at hv'
    exact List.mem_range.mpr (by simp [φ,hi,hv'])
  · intro i hi; simp [φ,Nat.not_lt_of_ge hi]
  · intro i
    simp only [φ,dite_eq_left (Nat.mod_lt _ hl)]
    exact (hv i).2

#print axioms pattern_sparse

end TightTuran.Five

