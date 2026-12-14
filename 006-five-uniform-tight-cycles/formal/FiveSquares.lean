import FiveBridge

/-! Exact conditional-square identity for the five-uniform inequality. -/
namespace TightTuran.Five
set_option maxHeartbeats 2000000

abbrev Signal := Slot → Bool
abbrev Vector := Slot → Int

def inner (X Y : Vector) : Int :=
  X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2 + X 3 * Y 3 + X 4 * Y 4

def bitVec (F : Signal) : Vector := fun i => (F i).toNat

def center (k : Int) (M F : Signal) : Vector :=
  fun i => k * bitVec F i - weight5 F * bitVec M i

theorem inner_symm (X Y : Vector) : inner X Y = inner Y X := by
  unfold inner; grind

theorem inner_rescale (a b : Int) (X Y : Vector) :
    inner (fun i => a*X i) (fun i => b*Y i) = a*b*inner X Y := by
  unfold inner; grind

theorem bits_iff (x y : Bool) :
    ((x && y).toNat : Int) = (x.toNat : Int) * y.toNat := by
  cases x <;> cases y <;> decide

theorem inner_bits (F G : Signal) :
    inner (bitVec F) (bitVec G) = (common5 F G : Int) := by
  simp only [inner,bitVec,common5,weight5,Int.natCast_add,bits_iff]

theorem bits_le {F G : Signal} (h : ∀ i, F i = true → G i = true) :
    weight5 F ≤ weight5 G := by
  have hx : ∀ i, (F i).toNat ≤ (G i).toNat := by
    intro i
    cases he : F i with
    | true => rw [h _ he]; exact Nat.le_refl _
    | false => simp
  unfold weight5
  have a := hx 0;have b := hx 1;have c := hx 2;have d := hx 3;have e := hx 4
  omega

theorem bits_subset {F G : Signal} (h : ∀ i, F i = true → G i = true) :
    inner (bitVec F) (bitVec G) = (weight5 F : Int) := by
  have e : (fun i => F i && G i) = F := by
    funext i
    cases he : F i with
    | false => rfl
    | true => simp [h i he]
  rw [inner_bits,common5,e]

theorem centered_inner {k : Int} {M F G : Signal} (hk : (weight5 M : Int) = k)
    (hf : ∀ i, F i = true → M i = true) (hg : ∀ i, G i = true → M i = true) :
    inner (center k M F) (center k M G) =
      k * (k * common5 F G - (weight5 F : Int) * weight5 G) := by
  have form : inner (center k M F) (center k M G) =
      k * k * inner (bitVec F) (bitVec G) -
      k * weight5 G * inner (bitVec F) (bitVec M) -
      k * weight5 F * inner (bitVec M) (bitVec G) +
      (weight5 F : Int) * weight5 G * inner (bitVec M) (bitVec M) := by
    unfold inner center
    grind
  have h0 : ∀ i, M i = true → M i = true := fun _ h => h
  rw [form,bits_subset hf,inner_symm (bitVec M) (bitVec G),bits_subset hg,
      bits_subset h0,hk,inner_bits]
  grind

def freeVec (F : Signal) : Vector := fun i =>
  Z (weight5 F) * center 5 (fun _ => true) F i

theorem freeVec_inner (F G : Signal) :
    inner (freeVec F) (freeVec G) =
      Z (weight5 F) * Z (weight5 G) *
      (5 * (5 * (common5 F G : Int) - (weight5 F : Int) * weight5 G)) := by
  unfold freeVec
  rw [inner_rescale]
  rw [centered_inner (by decide) (fun _ _ => rfl) (fun _ _ => rfl)]

def Class4 (c F : Signal) := weight5 c = 1 ∧ label c F = 4

def active4 (c F : Signal) : Vector :=
  if weight5 c = 1 ∧ label c F = 4 then
    fun i => 49380 * center 4 (fun j => !c j) F i
  else fun _ => 0

def SingleColor (c F : Signal) : Prop :=
  ∀ i j, F i = true → F j = true → c i = c j

theorem active4_aux {c F : Signal} (h : SingleColor c F)
    (a : weight5 c = 1 ∧ label c F = 4) :
    weight5 F = 3 ∧ (∀ i, F i = true → (!c i) = true) := by
  obtain ⟨hc,hl⟩ := a
  unfold label at hl
  split at hl
  · rename_i hsub
    have ht := bits_le hsub
    omega
  · rename_i hn
    refine ⟨by omega,?_⟩
    intro i hi
    cases he : c i with
    | false => rfl
    | true => exact False.elim (hn (fun j hj => (h _ _ hj hi).trans he))

theorem complement_weight (c : Signal) :
    weight5 (fun j => !c j) + weight5 c = 5 := by
  have b : ∀ i, (!c i).toNat + (c i).toNat = 1 := by
    intro i; cases c i <;> rfl
  have h0 := b 0;have h1 := b 1;have h2 := b 2;have h3 := b 3;have h4 := b 4
  unfold weight5
  simp only
  omega

theorem active4_inner {c F G : Signal} (hf : SingleColor c F) (hg : SingleColor c G)
    (e : weight5 c = 1) :
    5 * inner (active4 c F) (active4 c G) =
      4 * (if label c F = 4 ∧ label c G = 4 then (49380 : Int)^2 * (5 * (4 * common5 F G - 9))
      else 0) := by
  unfold active4
  by_cases af : label c F = 4
  · by_cases ag : label c G = 4
    · have hf' := active4_aux hf ⟨e,af⟩
      have hg' := active4_aux hg ⟨e,ag⟩
      have hc := complement_weight c
      rw [ite_eq_left ⟨e,af⟩,ite_eq_left ⟨e,ag⟩,ite_eq_left ⟨af,ag⟩,inner_rescale,
        centered_inner (by omega) hf'.2 hg'.2,hf'.1,hg'.1]
      grind
    · simp [ag,e,inner]
  · simp [af,e,inner]

def realEdge (e : Bool) : Int := if e then (factor : Int) else 0
def primary (e : Bool) (c F : Signal) : Int :=
  if e then if weight5 c=1 then R1 (label c F) else R2 (label c F)
  else U (weight5 F)
def second (e : Bool) (F : Signal) : Int := if e then 0 else W (weight5 F)
def multiplier (e : Bool) : Int := if e then 25 else 12
def profileVector (e : Bool) (c F : Signal) :=
  if e then active4 c F else freeVec F

theorem score_identity {e : Bool} {c F G : Signal} (hc : weight5 c = 1 ∨ weight5 c = 2)
    (hf : e = true → SingleColor c F) (hg : e = true → SingleColor c G) :
    20 * (localScore e c F G - realEdge e) =
      600 * (primary e c F * primary e c G) + 600 * (second e F * second e G) +
      multiplier e * inner (profileVector e c F) (profileVector e c G) := by
  cases e with
  | false =>
    simp only [localScore,realEdge,primary,second,multiplier,profileVector,value,freeVec_inner,
      Bool.false_eq_true,↓reduceIte]
    grind
  | true =>
    rcases hc with h|h
    · have hi := active4_inner (hf rfl) (hg rfl) h
      simp only [localScore,realEdge,primary,second,multiplier,profileVector,value,
        h,↓reduceIte,Nat.succ_ne_zero]
      grind
    · simp [localScore,realEdge,primary,second,multiplier,profileVector,value,active4,h,inner]
      grind

variable {V : Type} {H : Host V} {x : Window V} {c : Signal}

theorem test_color (hs : Symmetric H) (ha : H x) (hc : Mark H x c)
    (v : V) : SingleColor c (tests H x v) := by
  intro i j hi hj
  simp only [tests,decide_eq_true_eq] at hi hj
  exact local_constraint hs ha ha ⟨0,fun _ _ => rfl⟩ hc hi hj

/-- A finite (multiset) sum. No assumptions on the list are required. -/
def total {α : Type} (l : List α) (f : α → Int) := (l.map f).sum

variable {α β : Type}

theorem total_add (l : List α) (f g : α → Int) :
    total l (fun a => f a + g a) = total l f + total l g := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem total_const (l : List α) (c : Int) : total l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Int.natCast_add]
    grind

theorem total_smul (l : List α) (c : Int) (f : α → Int) :
    total l (fun a => c * f a) = c * total l f := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,ih]
    grind

theorem total_right (l : List α) (c : Int) (f : α → Int) :
    total l (fun a => f a * c) = total l f * c := by
  rw [Int.mul_comm (total l f),← total_smul]
  exact congrArg (total l) (funext fun i => Int.mul_comm _ _)

theorem total_zero (l : List α) : total l (fun _ => 0) = 0 := by simp [total_const]

theorem total_mono {l : List α} {f g : α → Int} (h : ∀ a, f a ≤ g a) :
    total l f ≤ total l g := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    change f a + total l f ≤ g a + total l g
    exact Int.add_le_add (h a) ih

theorem total_comm (l : List α) (r : List β) (f : α → β → Int) :
    total l (fun a => total r (f a)) = total r (fun b => total l (fun a => f a b)) := by
  induction l with
  | nil =>
    change 0 = total r (fun _ => 0)
    exact (total_zero _).symm
  | cons a l ih =>
    change total r (f a) + total l (fun a => total r (f a)) =
      total r (fun b => f a b + total l (fun a => f a b))
    rw [total_add,ih]

def double (l : List α) (f : α → α → Int) := total l (fun a => total l (f a))

theorem double_add (l : List α) (f g : α → α → Int) :
    double l (fun a b => f a b + g a b) = double l f + double l g := by
  simp only [double,total_add]

theorem double_smul (l : List α) (c : Int) (f : α → α → Int) :
    double l (fun a b => c*f a b) = c*double l f := by
  simp only [double,total_smul]

theorem double_nonneg (l : List α) (f : α → Int) : 0 ≤ double l (fun a b => f a * f b) := by
  unfold double
  simp only [total_smul,total_right]
  by_cases h : 0 ≤ total l f
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem double_inner (l : List α) (f : α → Vector) :
    0 ≤ double l (fun a b => inner (f a) (f b)) := by
  simp only [inner,double_add]
  have h := fun i => double_nonneg l (fun a => f a i)
  exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
    (Int.add_nonneg (h 0) (h 1)) (h 2)) (h 3)) (h 4)

theorem conditional (hs : Symmetric H) (hc : Mark H x c) (l : List V) :
    l.length * ((l.length : Int) * realEdge (memEdge H x)) ≤
    double l (fun a b => localScore (memEdge H x) c (tests H x a) (tests H x b)) := by
  let e := memEdge H x
  let f := tests H x
  let base := realEdge e
  let a := fun i => primary e c (f i)
  let b := fun i => second e (f i)
  let v := fun i => profileVector e c (f i)
  let s := fun i j => localScore e c (f i) (f j)
  have h : (fun i j => 20*s i j) =
      fun i j => 20*base + (600*(a i*a j) + 600*(b i*b j) + multiplier e * inner (v i) (v j)) := by
    funext i j
    have hcol : ∀ z, e=true → SingleColor c (f z) :=
      fun z he => test_color hs ((memEdge_true _ _).mp he) hc z
    have h' := score_identity hc.1 (hcol i) (hcol j)
    change 20*(s i j - base) =
      600*(a i*a j) + 600*(b i*b j) + multiplier e * inner (v i) (v j) at h'
    omega
  have ht := congrArg (double l) h
  rw [double_smul,double_add,double_add,double_add,double_smul,double_smul,double_smul] at ht
  have h0 : double l (fun _ _ => 20*base) = 20*(l.length * ((l.length : Int)*base)) := by
    simp only [double,total_const]; grind
  rw [double_smul] at h0
  rw [h0,double_smul] at ht
  have ha := double_nonneg l a
  have hb := double_nonneg l b
  have hv := Int.mul_nonneg (show 0 ≤ multiplier e by cases e <;> decide) (double_inner l v)
  change l.length * ((l.length : Int)*base) ≤ double l s
  omega

#print axioms conditional

end TightTuran.Five
