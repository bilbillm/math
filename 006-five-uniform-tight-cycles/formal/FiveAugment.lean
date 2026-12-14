import FiveBits

/-! Certified augmentation by one vertex.  Each child supplies an explicit
relabeling and an already checked continuation to seven positions. -/
namespace TightTuran.Five

abbrev Relation := Nat → Nat → Bool
def Simple (f : Relation) : Prop := (∀ i, f i i = false) ∧ (∀ i j, f i j = f j i)
def edge (g i j : Nat) : Bool := has (neighbors g i) j

def Represents (n : Nat) (f : Relation) (g : Nat) : Prop :=
  ∃ p : Nat → Nat, (∀ i, i < n → p i < n) ∧
    (∀ j, j < n → ∃ i, i < n ∧ p i = j) ∧
    (∀ i, i < n → ∀ j, j < n → (p i = p j → i = j) ∧ edge g i j = f (p i) (p j))

def Covers (n g : Nat) := ∀ f : Relation, Simple f → Represents n f g →
  ∃ h, Represents 7 f h ∧ Good h

theorem leaf {g : Nat} {hint : Pair} (proof : cert g hint = true) : Covers 7 g :=
  fun _ _ hg => ⟨g,hg,cert_correct proof⟩

structure Child (n : Nat) where
  graph : Nat
  perm : Nat
  covered : Covers (n+1) graph

def extract (w i : Nat) : Nat := (w >>> (3*i)) &&& 7

def extend (n g b i j : Nat) : Bool :=
  if i = n then (if j = n then false else has b j)
  else if j = n then has b i else edge g i j

def verifies {n : Nat} (g b : Nat) (c : Child n) : Bool :=
  let p := extract c.perm
  let l := List.range (n+1)
  l.all fun i =>
    decide (p i < n+1) && (l.any fun j => p j == i) &&
    l.all fun j => ((p i != p j) || (i == j)) &&
      (edge c.graph i j == extend n g b (p i) (p j))

def scan {n : Nat} (g : Nat) : Nat → List (Child n) → Bool
 | _,[] => true
 | i,c::t => verifies g i c && scan g (i+1) t

def tag (f : Nat → Bool) : Nat → Nat
 | 0 => 0
 | k+1 => (if f 0 then 1 else 0) + 2 * tag (fun i => f (i+1)) k

theorem tag_lt (f : Nat → Bool) (n : Nat) : tag f n < 2^n := by
  induction n generalizing f with
  | zero => simp [tag]
  | succ n ih =>
    specialize ih (fun i => f (i+1))
    rw [tag,Nat.pow_succ]
    split <;> omega

theorem has_bit (x i : Nat) : has x i = x.testBit i := by
  apply Bool.eq_iff_iff.mpr
  simp only [has,bit,Nat.shiftLeft_eq,Nat.one_mul,bne_iff_ne,ne_eq]
  constructor
  · intro h
    cases hx : x.testBit i with
    | true => rfl
    | false =>
      apply False.elim
      apply h
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases he : i=j
      · subst j; simp [Nat.testBit_and,hx]
      · simp [Nat.testBit_and,he]
  · intro hi he
    have q := congrArg (fun z : Nat => z.testBit i) he
    simp [Nat.testBit_and,hi] at q

theorem tag_at (f : Nat → Bool) (n i : Nat) (hi : i<n) : has (tag f n) i = f i := by
  rw [has_bit]
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      rw [tag,Nat.testBit_zero,Nat.add_mul_mod_self_left]
      cases hx : f 0 <;> simp
    | succ i =>
      rw [tag,Nat.testBit_succ,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (by split <;> decide),Nat.zero_add]
      simpa [has_bit] using ih (fun i => f (i+1)) i (by omega)

theorem scan_at {n g b i : Nat} {t : List (Child n)}
    (h : scan g i t = true) (lo : i ≤ b) (hi : b < i+t.length) :
    ∃ c : Child n, verifies g b c = true := by
  induction t generalizing i with
  | nil => simp at hi; omega
  | cons a t ih =>
    rw [scan,Bool.and_eq_true] at h
    by_cases he : i=b
    · subst b; exact ⟨a,h.1⟩
    · simp only [List.length_cons] at hi
      exact ih h.2 (by omega) (by omega)

theorem covers_step {n g : Nat} (t : List (Child n))
    (h : (t.length == 2^n && scan g 0 t) = true) : Covers n g := by
  intro f hf hp
  obtain ⟨p,pb,ps,hp⟩ := hp
  have pi : ∀ i, i<n → ∀ j, j<n → p i = p j → i = j :=
    fun i hi j hj => (hp i hi j hj).1
  let q := fun i => if i = n then n else p i
  have qb : ∀ i, i<n+1 → q i < n+1 := by
    intro i hi; unfold q; split
    · omega
    · exact Nat.lt_succ_of_lt (pb i (by omega))
  have qs : ∀ j, j<n+1 → ∃ i, i<n+1 ∧ q i = j := by
    intro j hj
    by_cases he : j = n
    · exact ⟨n,by omega,by simp [q,he]⟩
    · obtain ⟨i,hi,hi'⟩ := ps j (by omega)
      exact ⟨i,by omega,by simp [q,show i≠n by omega,hi']⟩
  have qi : ∀ i, i<n+1 → ∀ j, j<n+1 → q i = q j → i = j := by
    intro i hi j hj
    unfold q; split <;> split
    · omega
    · have := pb j (by omega); omega
    · have := pb i (by omega); omega
    · exact pi _ (by omega) _ (by omega)
  let b := tag (fun i => f n (p i)) n
  have ex : ∀ i, i<n+1 → ∀ j, j<n+1 → extend n g b i j = f (q i) (q j) := by
    intro i hi j hj
    by_cases a : i=n
    · subst i
      by_cases d : j=n
      · subst j; simp [extend,q,hf.1]
      · simp [extend,q,d,b,tag_at _ n j (by omega)]
    · by_cases d : j=n
      · subst j
        simpa [extend,q,a,b,tag_at _ n i (by omega)] using hf.2 n (p i)
      · simp [extend,q,a,d,(hp i (by omega) j (by omega)).2]
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  have bl : b < 0+t.length := by rw [Nat.zero_add,h.1]; exact tag_lt _ _
  obtain ⟨c,hc⟩ := scan_at h.2 (Nat.zero_le b) bl
  apply c.covered f hf
  let r := extract c.perm
  simp only [verifies,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,
    List.any_eq_true,beq_iff_eq,Bool.or_eq_true,bne_iff_ne] at hc
  have rb : ∀ i, i < n+1 → r i < n+1 := fun i hi => (hc i hi).1.1
  refine ⟨fun i => q (r i), fun i hi => qb _ (rb i hi), ?_, ?_⟩
  · intro j hj
    obtain ⟨a,ha,e⟩ := qs j hj
    obtain ⟨i,hi,he⟩ := (hc a ha).1.2
    exact ⟨i,hi,(congrArg q he).trans e⟩
  · intro i hi j hj
    obtain ⟨inj,e⟩ := (hc i hi).2 j hj
    refine ⟨fun hq => ?_, e.trans (ex _ (rb i hi) _ (rb j hj))⟩
    exact inj.resolve_left (fun hne => hne (qi _ (rb i hi) _ (rb j hj) hq))

theorem zero_rep (f : Relation) : Represents 0 f 0 := by
  refine ⟨id,?_,?_,?_⟩ <;> intro i hi <;> omega

#print axioms covers_step
end TightTuran.Five
