import FiveSquares

/-! Reorder the seven iid samples, collect conditional squares, and normalize. -/
namespace TightTuran.Five
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {V : Type}

abbrev Args5 (V : Type) := V → V → V → V → V → Int
abbrev Args7 (V : Type) := V → V → V → V → V → V → V → Int

def integrate5 (l : List V) (F : Args5 V) : Int :=
  total l (fun a => total l (fun b => total l (fun c => total l (fun d => total l (fun e => F a b c d e)))))

def integrate7 (l : List V) (F : Args7 V) : Int :=
  total l (fun a => total l (fun b => total l (fun c => total l (fun d => total l (fun e => total l (fun f => total l (fun g => F a b c d e f g)))))))

theorem integrate5_mono {F G : Args5 V} (l : List V)
    (h : ∀ a b c d e, F a b c d e ≤ G a b c d e) :
    integrate5 l F ≤ integrate5 l G :=
  total_mono (fun a => total_mono (fun b => total_mono (fun c =>
    total_mono (fun d => total_mono (fun e => h a b c d e)))))

theorem integrate7_mono {F G : Args7 V} (l : List V)
    (h : ∀ a b c d e f g, F a b c d e f g ≤ G a b c d e f g) :
    integrate7 l F ≤ integrate7 l G :=
  total_mono (fun a => total_mono (fun b => total_mono (fun c =>
    total_mono (fun d => total_mono (fun e => total_mono (fun f =>
      total_mono (fun g => h a b c d e f g)))))))

theorem integrate5_smul (l : List V) (u : Int) (F : Args5 V) :
    integrate5 l (fun a b c d e => u * F a b c d e) = u * integrate5 l F := by
  simp only [integrate5,total_smul]

theorem integrate7_add (l : List V) (F G : Args7 V) :
    integrate7 l (fun a b c d e f g => F a b c d e f g + G a b c d e f g) =
    integrate7 l F + integrate7 l G := by
  simp only [integrate7,total_add]

theorem integrate7_const (l : List V) (c : Int) :
    integrate7 l (fun _ _ _ _ _ _ _ => c) = (l.length : Int)^7 * c := by
  simp only [integrate7,total_const]; grind

theorem integrate7_sum {α : Type} (l : List V) (r : List α) (F : α → Args7 V) :
    integrate7 l (fun a b c d e f g => total r (fun j => F j a b c d e f g)) =
    total r (fun j => integrate7 l (F j)) := by
  induction r with
  | nil => change integrate7 l (fun _ _ _ _ _ _ _ => 0) = 0; rw [integrate7_const]; grind
  | cons i t ih =>
    change integrate7 l (fun a b c d e f g =>
      F i a b c d e f g + total t (fun j => F j a b c d e f g)) =
      integrate7 l (F i) + total t (fun j => integrate7 l (F j))
    rw [integrate7_add,ih]

def swapArgs0 (F : Args7 V) : Args7 V := fun a b c d e f g => F b a c d e f g
theorem commute0 (l : List V) (F : Args7 V) :
    integrate7 l (swapArgs0 F) = integrate7 l F := by
  unfold integrate7 swapArgs0
  apply total_comm

def swapArgs1 (F : Args7 V) : Args7 V := fun a b c d e f g => F a c b d e f g
theorem commute1 (l : List V) (F : Args7 V) :
    integrate7 l (swapArgs1 F) = integrate7 l F := by
  unfold integrate7 swapArgs1
  apply congrArg (total l); funext a
  apply total_comm

def swapArgs2 (F : Args7 V) : Args7 V := fun a b c d e f g => F a b d c e f g
theorem commute2 (l : List V) (F : Args7 V) :
    integrate7 l (swapArgs2 F) = integrate7 l F := by
  unfold integrate7 swapArgs2
  apply congrArg (total l); funext a
  apply congrArg (total l); funext b
  apply total_comm

def swapArgs3 (F : Args7 V) : Args7 V := fun a b c d e f g => F a b c e d f g
theorem commute3 (l : List V) (F : Args7 V) :
    integrate7 l (swapArgs3 F) = integrate7 l F := by
  unfold integrate7 swapArgs3
  apply congrArg (total l); funext a
  apply congrArg (total l); funext b
  apply congrArg (total l); funext c
  apply total_comm

def swapArgs4 (F : Args7 V) : Args7 V := fun a b c d e f g => F a b c d f e g
theorem commute4 (l : List V) (F : Args7 V) :
    integrate7 l (swapArgs4 F) = integrate7 l F := by
  unfold integrate7 swapArgs4
  apply congrArg (total l); funext a
  apply congrArg (total l); funext b
  apply congrArg (total l); funext c
  apply congrArg (total l); funext d
  apply total_comm

def swapArgs5 (F : Args7 V) : Args7 V := fun a b c d e f g => F a b c d e g f
theorem commute5 (l : List V) (F : Args7 V) :
    integrate7 l (swapArgs5 F) = integrate7 l F := by
  unfold integrate7 swapArgs5
  apply congrArg (total l); funext a
  apply congrArg (total l); funext b
  apply congrArg (total l); funext c
  apply congrArg (total l); funext d
  apply congrArg (total l); funext e
  apply total_comm

def asSeven (a b c d e f g : V) : Nat → V
 | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => g

def asFive (a b c d e : V) : Window V := fun i =>
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | _ => e

def toPair (p : Pair) (F : Args7 V) : Args7 V := fun a b c d e f g =>
  let w := asSeven a b c d e f g
  let z := w ∘ skip p.1 p.2
  F (z 0) (z 1) (z 2) (z 3) (z 4) (w p.1) (w p.2)

theorem integrate7_pair (l : List V) (F : Args7 V) {p : Pair} (hp : p ∈ pairs) :
    integrate7 l (toPair p F) = integrate7 l F := by
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change integrate7 l (swapArgs1 (swapArgs0 (swapArgs2 (swapArgs1 (swapArgs3 (swapArgs2 (swapArgs4 (swapArgs3 (swapArgs5 (swapArgs4 (F))))))))))) = _
    simp only [commute4,commute5,commute3,commute2,commute1,commute0]
  · change integrate7 l (swapArgs0 (swapArgs2 (swapArgs1 (swapArgs3 (swapArgs2 (swapArgs4 (swapArgs3 (swapArgs5 (swapArgs4 (F)))))))))) = _
    simp only [commute4,commute5,commute3,commute2,commute1,commute0]
  · change integrate7 l (swapArgs0 (swapArgs1 (swapArgs3 (swapArgs2 (swapArgs4 (swapArgs3 (swapArgs5 (swapArgs4 (F))))))))) = _
    simp only [commute4,commute5,commute3,commute2,commute1,commute0]
  · change integrate7 l (swapArgs0 (swapArgs1 (swapArgs2 (swapArgs4 (swapArgs3 (swapArgs5 (swapArgs4 (F)))))))) = _
    simp only [commute4,commute5,commute3,commute2,commute1,commute0]
  · change integrate7 l (swapArgs0 (swapArgs1 (swapArgs2 (swapArgs3 (swapArgs5 (swapArgs4 (F))))))) = _
    simp only [commute4,commute5,commute3,commute2,commute1,commute0]
  · change integrate7 l (swapArgs0 (swapArgs1 (swapArgs2 (swapArgs3 (swapArgs4 (F)))))) = _
    simp only [commute4,commute3,commute2,commute1,commute0]
  · change integrate7 l (swapArgs2 (swapArgs1 (swapArgs3 (swapArgs2 (swapArgs4 (swapArgs3 (swapArgs5 (swapArgs4 (F))))))))) = _
    simp only [commute4,commute5,commute3,commute2,commute1]
  · change integrate7 l (swapArgs1 (swapArgs3 (swapArgs2 (swapArgs4 (swapArgs3 (swapArgs5 (swapArgs4 (F)))))))) = _
    simp only [commute4,commute5,commute3,commute2,commute1]
  · change integrate7 l (swapArgs1 (swapArgs2 (swapArgs4 (swapArgs3 (swapArgs5 (swapArgs4 (F))))))) = _
    simp only [commute4,commute5,commute3,commute2,commute1]
  · change integrate7 l (swapArgs1 (swapArgs2 (swapArgs3 (swapArgs5 (swapArgs4 (F)))))) = _
    simp only [commute4,commute5,commute3,commute2,commute1]
  · change integrate7 l (swapArgs1 (swapArgs2 (swapArgs3 (swapArgs4 (F))))) = _
    simp only [commute4,commute3,commute2,commute1]
  · change integrate7 l (swapArgs3 (swapArgs2 (swapArgs4 (swapArgs3 (swapArgs5 (swapArgs4 (F))))))) = _
    simp only [commute4,commute5,commute3,commute2]
  · change integrate7 l (swapArgs2 (swapArgs4 (swapArgs3 (swapArgs5 (swapArgs4 (F)))))) = _
    simp only [commute4,commute5,commute3,commute2]
  · change integrate7 l (swapArgs2 (swapArgs3 (swapArgs5 (swapArgs4 (F))))) = _
    simp only [commute4,commute5,commute3,commute2]
  · change integrate7 l (swapArgs2 (swapArgs3 (swapArgs4 (F)))) = _
    simp only [commute4,commute3,commute2]
  · change integrate7 l (swapArgs4 (swapArgs3 (swapArgs5 (swapArgs4 (F))))) = _
    simp only [commute4,commute5,commute3]
  · change integrate7 l (swapArgs3 (swapArgs5 (swapArgs4 (F)))) = _
    simp only [commute4,commute5,commute3]
  · change integrate7 l (swapArgs3 (swapArgs4 (F))) = _
    simp only [commute4,commute3]
  · change integrate7 l (swapArgs5 (swapArgs4 (F))) = _
    simp only [commute4,commute5]
  · change integrate7 l (swapArgs4 (F)) = _
    simp only [commute4]
  · change integrate7 l (F) = _
    rfl

theorem five_expand (x : Window V) : asFive (x 0) (x 1) (x 2) (x 3) (x 4) = x := by
  funext i
  have h : ∀ j : Slot, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide +kernel
  rcases h i with rfl|rfl|rfl|rfl|rfl <;> rfl

noncomputable def count5 (H : Host V) (l : List V) : Int :=
  integrate5 l fun a b c d e => (memEdge H (asFive a b c d e)).toNat

noncomputable def rooted (H : Host V) (C : Window V → Signal) : Args7 V :=
  fun a b c d e f g =>
    let x := asFive a b c d e
    localScore (memEdge H x) (C x) (tests H x g) (tests H x f)

theorem raw_as_pair (H : Host V) (C : Window V → Signal) (p : Pair) (a b c d e f g : V) :
    toPair p (rooted H C) a b c d e f g = rawScore H C (asSeven a b c d e f g) p := by
  simp only [toPair,rooted,rawScore,five_expand]

theorem rooted_upper {H : Host V} (hs : Symmetric H) {C : Window V → Signal}
    (hm : ∀ x, Mark H x (C x)) (l : List V) :
    21 * integrate7 l (rooted H C) ≤ (l.length : Int)^7 * target := by
  let T := fun p => toPair p (rooted H C)
  have ht : ∀ a b c d e f g, total pairs (fun p => T p a b c d e f g) ≤ (target : Int) := by
    intro a b c d e f g
    simp only [T,total,raw_as_pair]
    exact seven_score hs hm _
  have hb := integrate7_mono l ht
  rw [integrate7_const,integrate7_sum l pairs T] at hb
  have he : total pairs (fun j => integrate7 l (T j)) = total pairs (fun _ => integrate7 l (rooted H C)) := by
    unfold total
    rw [List.map_congr_left (f:=fun j => integrate7 l (T j))
        (g:=fun _ => integrate7 l (rooted H C)) (fun _ h => integrate7_pair l _ h)]
  rw [he,total_const] at hb
  exact hb

theorem realEdge_nat (e : Bool) : realEdge e = factor * (e.toNat : Int) := by
  cases e <;> simp [realEdge]

theorem rooted_lower {H : Host V} (hs : Symmetric H) {C : Window V → Signal}
    (hm : ∀ x, Mark H x (C x)) (l : List V) :
    l.length * ((l.length : Int) * (factor * count5 H l)) ≤ integrate7 l (rooted H C) := by
  have hx : ∀ a b c d e,
      (l.length : Int) * (l.length * (factor * ((memEdge H (asFive a b c d e)).toNat : Int))) ≤
       double l (rooted H C a b c d e) := by
    intro a b c d e
    rw [← realEdge_nat]
    have h := conditional hs (hm (asFive a b c d e)) l
    rw [double,total_comm l l] at h
    exact h
  have h := integrate5_mono l hx
  rw [integrate5_smul,integrate5_smul,integrate5_smul] at h
  exact h

/-- All finite lists and arbitrary symmetric five-place predicates.
The count uses order and replacement. No injectivity assumption is needed. -/
theorem hom_free_bound {H : Host V} (hs : Symmetric H) {L : Nat}
    (hl : 100 ≤ L) (h5 : L%5 ≠ 0) (h : ¬Closed H L)
    (l : List V) (hlst : 0 < l.length) :
    2000000000 * count5 H l ≤ 996652441 * (l.length : Int)^5 := by
  let C := fun x => Classical.choose (exists_mark (x:=x) hs hl h5 h)
  have hm : ∀ x, Mark H x (C x) := fun x => Classical.choose_spec (exists_mark (x:=x) hs hl h5 h)
  have hh := Int.le_trans (Int.mul_le_mul_of_nonneg_left (rooted_lower hs hm l)
    (show (0 : Int) ≤ 21 by decide)) (rooted_upper hs hm l)
  have pos : 0 < (l.length : Int) := by omega
  have pos' := Int.mul_pos (Int.mul_pos pos pos) (show (0 : Int) < 3150 by decide)
  apply Int.le_of_mul_le_mul_left _ pos'
  calc
    _ = 21 * (l.length * ((l.length : Int) * (factor * count5 H l))) := by
      unfold factor; grind
    _ ≤ (l.length : Int)^7 * target := hh
    _ = _ := by unfold target; grind

theorem direct_hom_free_bound {H : Host V} (hs : Symmetric H) {L : Nat}
    (hl : 100 ≤ L) (h5 : L%5 ≠ 0) (h : ¬Hom H L (by omega))
    (l : List V) (hlst : 0 < l.length) :
    2000000000 * count5 H l ≤ 996652441 * (l.length : Int)^5 :=
  hom_free_bound hs hl h5 (fun p => h ((hom_iff_closed _).mpr p)) l hlst

#print axioms direct_hom_free_bound

end TightTuran.Five

