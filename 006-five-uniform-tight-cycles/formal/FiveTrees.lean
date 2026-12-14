import FiveWindows
import FiveAugment

/-! Pointwise mark selection from short legal transpositions. -/
namespace TightTuran.Five

def pairAt : Nat → Flip
| 0 => (0,1)
| 1 => (0,2)
| 2 => (0,3)
| 3 => (0,4)
| 4 => (1,2)
| 5 => (1,3)
| 6 => (1,4)
| 7 => (2,3)
| 8 => (2,4)
| 9 => (3,4)
| _ => (0,0)

def rankPair (i j : Slot) : Nat :=
  let a := min i.val j.val
  let b := max i.val j.val
  a*(9-a)/2 + b-a-1

theorem decode_pair : ∀ i j : Slot, i ≠ j → rankPair i j < 10 ∧
    (pairAt (rankPair i j) = (i,j) ∨ pairAt (rankPair i j) = (j,i)) := by decide +kernel

def bitsOf (m : Nat) (i : Slot) := m.testBit i.val
def weight5 (f : Slot → Bool) : Nat :=
  (f 0).toNat + (f 1).toNat + (f 2).toNat + (f 3).toNat + (f 4).toNat
def usable (m : Nat) := weight5 (bitsOf m) == 1 || weight5 (bitsOf m) == 2
def order5 (q : Nat) (i : Slot) : Slot := ⟨extract q i.val % 5, by omega⟩

def cutOK (g m : Nat) : Bool :=
  usable m && decide (∀ i j : Slot, i ≠ j → has g (rankPair i j) = true →
    bitsOf m i = bitsOf m j)

def treeOK (g a b c d q : Nat) : Bool :=
  has g a && has g b && has g c && has g d &&
  decide (∀ i j : Slot, order5 q i = order5 q j → i=j) &&
  decide (∀ i : Slot, four (pairAt a) (pairAt b) (pairAt c) (pairAt d)
       (order5 q (spin 1 i)) = order5 q i)

def Verdict (g : Nat) := (∃ m, cutOK g m = true) ∨ ∃ a b c d q, treeOK g a b c d q = true

theorem viaCut (g m : Nat) (h : cutOK g m = true) : Verdict g := .inl ⟨m,h⟩
theorem viaTree (g a b c d q : Nat) (h : treeOK g a b c d q = true) : Verdict g :=
  .inr ⟨a,b,c,d,q,h⟩

theorem extendVerdict {g : Nat} (p : ∀ n, n<g → Verdict n) (q : Verdict g) :
    ∀ n, n<g+1 → Verdict n :=
  Nat.forall_lt_succ_right.mpr ⟨p,q⟩

theorem noVerdictNeeded : ∀ n, n<0 → Verdict n := by intro n hn; omega

def Mark {V : Type} (H : Host V) (x : Window V) (f : Slot → Bool) :=
  (weight5 f = 1 ∨ weight5 f = 2) ∧
  ∀ i j, Adj H x i j → f i = f j

theorem mark_of_verdict (all : ∀ g, g < 1024 → Verdict g)
    {V : Type} {H : Host V} {x : Window V} (hs : Symmetric H)
    {L : Nat} (hl : 100 ≤ L) (h5 : L%5 ≠ 0) (avoid : ¬Closed H L) :
    ∃ f, Mark H x f := by
  classical
  let edgeAt := fun i => decide (Adj H x (pairAt i).1 (pairAt i).2)
  let g := tag edgeAt 10
  have hb : g < 1024 := tag_lt _ _
  have hg : ∀ i, has g i = true → Adj H x (pairAt i).1 (pairAt i).2 := by
    intro i hi
    by_cases h : i < 10
    · rw [show g = tag edgeAt 10 from rfl,tag_at _ _ _ h] at hi
      exact of_decide_eq_true hi
    · have he : g / 2^i = 0 := by
        have pow := Nat.pow_le_pow_right (show 0<2 by decide) (show 10≤i by omega)
        exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hb pow)
      rw [has_bit, Nat.testBit_eq_decide_div_mod_eq, he] at hi
      exact False.elim ((by decide : false ≠ true) hi)
  rcases all g hb with ⟨m,h⟩ | ⟨a,b,c,d,q,h⟩
  · simp only [cutOK,usable,Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    refine ⟨bitsOf m,h.1,?_⟩
    intro i j adj
    by_cases hj : i=j
    · rw [hj]
    have r := decode_pair i j hj
    apply h.2 i j hj
    rw [show g = tag edgeAt 10 from rfl, tag_at _ _ _ r.1]
    unfold edgeAt
    apply decide_eq_true
    rcases r.2 with e|e
    · simpa [e] using adj
    · rw [e]
      change Adj H x j i
      unfold Adj
      rw [swap_sym j i]
      exact adj
  · simp only [treeOK,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨ha,hb'⟩,hc⟩,hd⟩,hq⟩,ho⟩
    exact False.elim (avoid (four_closed hs hl h5 (hg a ha) (hg b hb') (hg c hc) (hg d hd) hq ho))

theorem local_constraint {V : Type} {H : Host V} {x y : Window V}
    (hs : Symmetric H) (hx : H x) (hy : H y) (h : One x y) {f : Slot → Bool}
    (hf : Mark H x f) {i j : Slot} {v : V} (hi : H (replace y i v)) (hj : H (replace y j v)) :
    f i = f j := hf.2 i j (triangle hs hx hy h hi hj)

#print axioms mark_of_verdict
#print axioms local_constraint
end TightTuran.Five
