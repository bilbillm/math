import Init

/-! Independent one-step marks on seven formal positions for the five-uniform certificate. -/
namespace TightTuran.Five

structure Cell where
  k : Nat
  i : Nat
  j : Nat
  common : Nat

def U : Nat → Int
| 0 => -8203 | 1 => 28981 | 2 => 1281 | 3 => -1926 | 4 => -17590 | _ => 14532
def W : Nat → Int
| 0 => -70114 | 1 => -58143 | 2 => -3326 | 3 => 5002 | 4 => 45730 | _ => 132679
def Z : Nat → Int
| 0 => 0 | 1 => -35895 | 2 => -842 | 3 => -1267 | 4 => -22954 | _ => 0
def R1 : Nat → Int
| 0 => 18193 | 1 => 48717 | 4 => 2267 | 5 => -27298 | _ => 0
def R2 : Nat → Int
| 2 => -35972 | 5 => 54128 | _ => 0

def target : Nat := 3139455189150
def factor : Nat := 30 * 100000^2

/-- The two possible contrasts multiplied by 30. In the occupied case the
three neighbors all lie in the majority class of size four. -/
def value (c : Cell) : Int :=
  let i := c.i
  let j := c.j
  let l := (c.common : Int)
  if c.k = 0 then
    30 * (U i * U j + W i * W j) + Z i * Z j * (3 * (5*l - (i : Int)*j))
  else if c.k = 1 then
    factor + 30 * R1 i * R1 j +
      (if i = 4 ∧ j = 4 then 49380^2 * (5 * (4*l - 9)) else 0)
  else
    factor + 30 * R2 i * R2 j


def vertices := [0,1,2,3,4,5,6]
def pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]
def marks := [1,2,3,4,5,6,8,9,10,12,16,17,18,20,24,32,33,34,36,40,48,64,65,66,68,72,80,96]

/-- Row-major 7 × 7 adjacency matrix in a single natural number. -/
def neighbors (g i : Nat) : Nat := (g >>> (7*i)) &&& 127
def bit (i : Nat) := 1 <<< i
def has (g i : Nat) : Bool := (g &&& bit i) != 0
def reduced (g i j : Nat) := neighbors g i &&& (127 ^^^ bit j)
def mono (A S : Nat) : Bool := ((S &&& A) == S) || ((S &&& A) == 0)
def valid (g i j A : Nat) : Bool := mono A (reduced g i j) && mono A (reduced g j i)
def moved (A j w : Nat) : Nat := if has A w then (A ^^^ bit w) ||| bit j else A

def oneSide (g i j A : Nat) : Bool :=
  vertices.all fun w => !has (reduced g i j) w || valid g i w (moved A j w)

def eligible (strict : Bool) (g u v A : Nat) : Bool :=
  !has A u && !has A v && valid g u v A &&
    (!strict || oneSide g u v A && oneSide g v u A)

def size (x : Nat) : Nat :=
  let y := x - ((x >>> 1) &&& 85)
  let z := (y &&& 51) + ((y >>> 2) &&& 51)
  (z &&& 15) + (z >>> 4)

def index (A F : Nat) : Nat :=
  if F &&& A == F then size F else size A + size F

def scored (F G A : Nat) : Int :=
  value ⟨size A,index A F,index A G,size (F &&& G)⟩

abbrev Pair := Nat × Nat
def options (strict : Bool) (g : Nat) (p : Pair) : List Int :=
  let u := p.1
  let v := p.2
  let F := reduced g u v
  let G := reduced g v u
  if has (neighbors g u) v then
    (marks.filter (eligible strict g u v)).map (scored F G)
  else
    [value ⟨0,size F,size G,size (F &&& G)⟩]

def best : List Int → Option Int
  | [] => none
  | x::xs => match best xs with
    | none => some x
    | some y => some (max x y)

theorem best_bounds {t : List Int} {x : Int} (h : x ∈ t) :
    ∃ b, best t = some b ∧ x ≤ b := by
  induction t with
  | nil => simp at h
  | cons y t ih =>
    rcases List.mem_cons.mp h with rfl|hh
    · cases hm : best t with
      | none => exact ⟨_,by simp [best,hm],Int.le_refl _⟩
      | some b => exact ⟨max x b,by simp [best,hm],by omega⟩
    · obtain ⟨b,hb,hx⟩ := ih hh
      exact ⟨max y b,by simp [best,hb],by omega⟩

def aggregate (strict : Bool) (g : Nat) : List Pair → Option Int
  | [] => some 0
  | p::t => match best (options strict g p), aggregate strict g t with
    | some x,some y => some (x+y)
    | _,_ => none

theorem aggregate_bounds {s : Pair → Int} {strict : Bool} {g : Nat}
    {ps : List Pair} (h : ∀ p ∈ ps, s p ∈ options strict g p) :
    ∃ b, aggregate strict g ps = some b ∧ (ps.map s).sum ≤ b := by
  induction ps with
  | nil => exact ⟨0,rfl,by simp⟩
  | cons p ps ih =>
    obtain ⟨x,hx,hu⟩ := best_bounds (h _ (.head _))
    obtain ⟨y,hy,hv⟩ := ih (fun p hp => h _ (.tail _ hp))
    exact ⟨x+y,by simp [aggregate,hx,hy],by simp; omega⟩

def check (strict : Bool) (g : Nat) : Bool :=
  match aggregate strict g pairs with
  | none => true
  | some s => decide (s ≤ (target : Int))

theorem forget_strict {g : Nat} {p : Pair} {x : Int} (h : x ∈ options true g p) :
    x ∈ options false g p := by
  simp only [options] at *
  split
  · rename_i e
    rw [ite_eq_left e] at h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    refine List.mem_map.mpr ⟨a,?_,rfl⟩
    obtain ⟨hm,hv⟩ := List.mem_filter.mp ha
    apply List.mem_filter.mpr
    refine ⟨hm,?_⟩
    simp [eligible] at hv ⊢
    exact hv.1
  · rename_i e
    rwa [ite_eq_right e] at h

theorem check_correct {g : Nat} {strict : Bool} {s : Pair → Int}
    (hc : check strict g = true) (h : ∀ p ∈ pairs, s p ∈ options true g p) :
    (pairs.map s).sum ≤ (target : Int) := by
  have h' : ∀ p ∈ pairs, s p ∈ options strict g p := by
    cases strict with
    | false => exact fun p hp => forget_strict (h p hp)
    | true => exact h
  obtain ⟨b,hb,hl⟩ := aggregate_bounds h'
  simp [check,hb] at hc
  exact Int.le_trans hl hc

theorem scaled_bound : target * 2000000000 = 996652441 * (21*factor) := by decide +kernel
theorem strict_subhalf : 2*996652441<2000000000 := by decide +kernel


set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- A pair of small indices either exhibits a core with no valid mark,
or selects the exact (7,1) or relaxed (7,0) score test. -/
def cert (g : Nat) (hint : Pair) : Bool :=
  if hint.1 = 7 then check (hint.2 == 1) g
  else pairs.contains hint && (options true g hint).isEmpty

def Good (g : Nat) := ∀ s : Pair → Int, (∀ p ∈ pairs, s p ∈ options true g p) →
    (pairs.map s).sum ≤ (target : Int)

theorem cert_correct {g : Nat} {hint : Pair} (hc : cert g hint = true) : Good g := by
  intro s hs
  unfold cert at hc
  split at hc
  · exact check_correct hc hs
  · simp only [Bool.and_eq_true,List.contains_iff_mem,List.isEmpty_iff] at hc
    have h := hs hint hc.1
    rw [hc.2] at h
    exact False.elim (List.not_mem_nil h)

theorem size_spec {n : Nat} (hn : n < 128) :
    size n = (vertices.filter (has n)).length := by
  have h : (List.range 128).all (fun x => size x == (vertices.filter (has x)).length) = true := by
    decide +kernel
  exact (beq_iff_eq.mp (List.all_eq_true.mp h n (List.mem_range.mpr hn)))

theorem marks_spec {n : Nat} (hn : n < 128) : n ∈ marks ↔ size n = 1 ∨ size n = 2 := by
  have h : (List.range 128).all
      (fun x => marks.contains x == ((size x == 1) || (size x == 2))) = true := by decide +kernel
  have e := List.all_eq_true.mp h n (List.mem_range.mpr hn)
  have e' := beq_iff_eq.mp e
  rw [← List.contains_iff_mem, e']
  simp

#print axioms cert_correct
#print axioms size_spec
#print axioms marks_spec

end TightTuran.Five

