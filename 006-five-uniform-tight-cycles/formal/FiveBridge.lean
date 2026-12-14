import FiveLevel0Part0
import FiveMark

/-! A seven-position inequality for every actual host configuration. -/
namespace TightTuran.Five
set_option maxHeartbeats 1000000

abbrev Seven := Fin 7

/-- A numbering of the five positions complementary to a vacant pair u,v. -/
structure Frame (u v : Nat) where
  front : u < 7
  back : v < 7
  ne : u ≠ v
  atSlot : Slot → Nat
  bound : ∀ i, atSlot i < 7
  left : ∀ i, atSlot i ≠ u
  right : ∀ i, atSlot i ≠ v
  one : ∀ i j, atSlot i = atSlot j → i = j
  onto : ∀ k, k < 7 → k ≠ u → k ≠ v → ∃ i, atSlot i = k

variable {u v : Nat} {V : Type} {H : Host V}

def skip (u v : Nat) (i : Slot) :=
  let a := min u v
  let b := max u v
  let k := if i.val < a then i.val else i.val+1
  if k < b then k else k+1

theorem skip_ok : ∀ u v : Seven, u ≠ v →
    (∀ i, skip u.val v.val i < 7) ∧
    (∀ i, skip u.val v.val i ≠ u.val) ∧
    (∀ i, skip u.val v.val i ≠ v.val) ∧
    (∀ i j, skip u.val v.val i = skip u.val v.val j → i=j) ∧
    (∀ k : Seven, k.val≠u.val → k.val≠v.val → ∃ i, skip u.val v.val i = k.val) := by
  decide +kernel

def standard (hu : u<7) (hv : v<7) (hne : u≠v) : Frame u v :=
  let h := skip_ok ⟨u,hu⟩ ⟨v,hv⟩ (fun e => hne (congrArg Fin.val e))
  ⟨hu,hv,hne,skip u v,h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun k hk => h.2.2.2.2 ⟨k,hk⟩⟩

def Frame.rev (a : Frame u v) : Frame v u :=
  ⟨a.back,a.front,a.ne.symm,a.atSlot,a.bound,a.right,a.left,a.one,
   fun k hk h1 h2 => a.onto k hk h2 h1⟩

def Frame.word (a : Frame u v) (f : Nat → V) : Window V := f ∘ a.atSlot

theorem Frame.same (hs : Symmetric H) (a b : Frame u v) (f : Nat → V)
    (h : H (a.word f)) : H (b.word f) := by
  have he : ∀ i, ∃ j, a.atSlot j = b.atSlot i :=
    fun i => a.onto _ (b.bound i) (b.left i) (b.right i)
  let p := fun i => Classical.choose (he i)
  have hp : ∀ i, a.atSlot (p i) = b.atSlot i := fun i => Classical.choose_spec (he i)
  have pi : Inj p := by
    intro i j e
    apply b.one
    rw [← hp i,← hp j,e]
  have eq : b.word f = a.word f ∘ p := by
    funext i
    exact congrArg f (hp i).symm
  rw [eq]
  exact hs _ h p pi

def Frame.slide (a : Frame u v) (i : Slot) : Frame u (a.atSlot i) := by
  let r := fun j => if j = i then v else a.atSlot j
  refine ⟨a.front,a.bound i,(a.left i).symm,r,?_,?_,?_,?_,?_⟩
  · intro j; unfold r; split; exact a.back; exact a.bound _
  · intro j; unfold r; split; exact a.ne.symm; exact a.left _
  · intro j
    unfold r
    split
    · exact (a.right _).symm
    · rename_i e; exact fun h => e (a.one _ _ h)
  · intro j k e
    unfold r at e
    split at e <;> split at e
    · exact (by grind)
    · exact False.elim ((a.right _) e.symm)
    · exact False.elim ((a.right _) e)
    · exact a.one _ _ e
  · intro k hk hu hne
    by_cases e : k = v
    · exact ⟨i,by simp [r,e]⟩
    · obtain ⟨j,hj⟩ := a.onto _ hk hu e
      have hji : j ≠ i := by intro d; subst j; exact hne hj.symm
      exact ⟨j,by simp [r,hji,hj]⟩

theorem Frame.slide_word (a : Frame u v) (i : Slot) (f : Nat → V) :
    (a.slide i).word f = replace (a.word f) i (f v) := by
  funext j
  by_cases h : j=i <;> simp [word,slide,replace,h]

noncomputable def occupied (H : Host V) (f : Nat → V) : Relation := by
  classical
  exact fun u v => decide (∃ a : Frame u v, H (a.word f))

theorem occupied_iff (hs : Symmetric H) (f : Nat → V) (a : Frame u v) :
    occupied H f u v = true ↔ H (a.word f) := by
  simp only [occupied,decide_eq_true_eq]
  exact ⟨fun ⟨b,hb⟩ => b.same hs a f hb,fun h => ⟨a,h⟩⟩

theorem occupied_simple (H : Host V) (f : Nat → V) : Simple (occupied H f) := by
  constructor
  · intro i
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [occupied,decide_eq_true_eq] at h
    obtain ⟨a,_⟩ := h
    exact a.ne rfl
  · intro i j
    apply Bool.eq_iff_iff.mpr
    simp only [occupied,decide_eq_true_eq]
    exact ⟨fun ⟨a,h⟩ => ⟨a.rev,h⟩, fun ⟨a,h⟩ => ⟨a.rev,h⟩⟩

structure Perm7 where
  num : Nat → Nat
  bound : ∀ i, i<7 → num i < 7
  onto : ∀ j, j<7 → ∃ i, i<7 ∧ num i = j
  one : ∀ i, i<7 → ∀ j, j<7 → num i = num j → i=j

def Frame.along (a : Frame u v) (p : Perm7) : Frame (p.num u) (p.num v) := by
  refine ⟨p.bound _ a.front,p.bound _ a.back,fun h => a.ne (p.one _ a.front _ a.back h),
    p.num ∘ a.atSlot,fun i => p.bound _ (a.bound i),?_,?_,?_,?_⟩
  · exact fun i e => a.left _ (p.one _ (a.bound i) _ a.front e)
  · exact fun i e => a.right _ (p.one _ (a.bound i) _ a.back e)
  · exact fun i j e => a.one _ _ (p.one _ (a.bound i) _ (a.bound j) e)
  · intro k hk hku hkv
    obtain ⟨z,hz,rfl⟩ := p.onto _ hk
    obtain ⟨i,hi⟩ := a.onto _ hz (fun e => hku (congrArg _ e)) (fun e => hkv (congrArg _ e))
    exact ⟨i,congrArg p.num hi⟩

theorem original (p : Perm7) (a : Frame (p.num u) (p.num v)) (hu : u<7) (hv : v<7) :
    ∃ b : Frame u v, ∀ i, p.num (b.atSlot i) = a.atSlot i := by
  let q := fun i => Classical.choose (p.onto _ (a.bound i))
  have hq : ∀ i, q i<7 ∧ p.num (q i) = a.atSlot i := fun i => Classical.choose_spec (p.onto _ (a.bound i))
  refine ⟨⟨hu,hv,fun h => a.ne (congrArg _ h),q,fun i => (hq i).1,?_,?_,?_,?_⟩,
      fun i => (hq i).2⟩
  · exact fun i e => a.left _ ((hq i).2.symm.trans (congrArg p.num e))
  · exact fun i e => a.right _ ((hq i).2.symm.trans (congrArg p.num e))
  · intro i j e
    apply a.one
    rw [← (hq i).2, ← (hq j).2, e]
  · intro k hk hku hkv
    obtain ⟨i,hi⟩ := a.onto _ (p.bound _ hk)
      (fun e => hku (p.one _ hk _ hu e)) (fun e => hkv (p.one _ hk _ hv e))
    exact ⟨i,p.one _ (hq i).1 _ hk ((hq i).2.trans hi)⟩

theorem vertex_mem {i : Nat} : i ∈ vertices ↔ i < 7 :=
  List.mem_range (m:=i) (n:=7)

def slots : List Slot := [0,1,2,3,4]

theorem slot_mem : ∀ i, i ∈ slots := by decide +kernel

theorem Frame.spread (a : Frame u v) :
    (u :: v :: slots.map a.atSlot).Perm vertices := by
  have nd : (slots.map a.atSlot).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact (show slots.Nodup by decide +kernel).imp (fun {i j} hij he => hij (a.one _ _ he))
  have nd' : (u :: v :: slots.map a.atSlot).Nodup := by
    rw [List.nodup_cons,List.nodup_cons]
    refine ⟨?_,?_,nd⟩
    · intro h
      rcases List.mem_cons.mp h with e|h
      · exact a.ne e
      · obtain ⟨i,_,e⟩ := List.mem_map.mp h
        exact a.left _ e
    · intro h
      obtain ⟨i,_,e⟩ := List.mem_map.mp h
      exact a.right _ e
  apply (List.perm_ext_iff_of_nodup nd' (by decide +kernel)).mpr
  intro t
  rw [vertex_mem,List.mem_cons,List.mem_cons,List.mem_map]
  constructor
  · rintro (rfl|rfl|⟨i,_,rfl⟩)
    · exact a.front
    · exact a.back
    · exact a.bound _
  · intro ht
    by_cases h : t=u
    · exact .inl h
    by_cases j : t=v
    · exact .inr (.inl j)
    obtain ⟨i,hi⟩ := a.onto _ ht h j
    exact .inr (.inr ⟨i,slot_mem _,hi⟩)

theorem count_cons {α} (p : α → Bool) (x : α) (xs : List α) :
    ((x::xs).filter p).length = (p x).toNat + (xs.filter p).length := by
  cases h : p x <;> simp [h,Nat.add_comm]

theorem Frame.pop (a : Frame u v) {m : Nat} (hm : m<128)
    (hl : has m u = false) (hr : has m v = false) :
    size m = weight5 (has m ∘ a.atSlot) := by
  rw [size_spec hm,← (a.spread.filter _).length_eq, count_cons,count_cons,hl,hr]
  simp only [slots,List.map_cons,List.map_nil,count_cons,List.filter_nil,List.length_nil,
    weight5, Function.comp_apply,show false.toNat=0 by rfl]
  omega

theorem has_inter (x y i : Nat) : has (x &&& y) i = (has x i && has y i) := by
  simp only [has_bit,Nat.testBit_and]

theorem has_low {m i : Nat} (hm : m<128) (hi : 7≤i) : has m i = false := by
  rw [has_bit]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (show 0<2 by decide) hi))

theorem same_bits {m n : Nat} (h : ∀ i, has m i = has n i) : m=n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simpa only [has_bit] using h i

theorem has_all {i : Nat} (hi : i<7) : has 127 i = true := by
  have h : ∀ i : Seven, has 127 i.val = true := by decide +kernel
  exact h ⟨i,hi⟩

theorem has_bit_mask (b i : Nat) : has (bit b) i = decide (b=i) := by
  simp [has_bit,bit,Nat.shiftLeft_eq]; exact Nat.testBit_two_pow

theorem has_red {g u v i : Nat} (hi : i<7) :
    has (reduced g u v) i = (edge g u i && decide (i ≠ v)) := by
  rw [reduced,has_inter]
  have h : has (127 ^^^ bit v) i = (has 127 i ^^ has (bit v) i) := by
    simp only [has_bit,Nat.testBit_xor]
  rw [h,has_all hi,has_bit_mask]
  by_cases hv : i=v <;> simp [edge,hv,Ne.symm]

theorem red_lt (g u v : Nat) : reduced g u v < 128 := by
  exact Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

def Describes (H : Host V) (f : Nat → V) (g : Nat) :=
  ∀ i, i<7 → ∀ j, j<7 → edge g i j = occupied H f i j

theorem Frame.test {f : Nat → V} {g : Nat} (hs : Symmetric H) (hg : Describes H f g)
    (a : Frame u v) (i : Slot) :
    has (reduced g u v) (a.atSlot i) = true ↔ H (replace (a.word f) i (f v)) := by
  rw [has_red (a.bound i),hg _ a.front _ (a.bound i),← a.slide_word i f]
  simpa [a.right i] using occupied_iff hs f (a.slide i)

theorem Frame.zeros {f : Nat → V} {g : Nat} (hg : Describes H f g) (a : Frame u v) :
    has (reduced g u v) u = false ∧ has (reduced g u v) v = false := by
  rw [has_red a.front,has_red a.back,hg _ a.front _ a.front,(occupied_simple H f).1]
  simp

def Paint (a : Frame u v) (A : Nat) (c : Slot → Bool) := ∀ i, has A (a.atSlot i) = c i

theorem Frame.encode (a : Frame u v) (c : Slot → Bool) :
    ∃ A, A < 128 ∧ Paint a A c ∧ has A u = false ∧ has A v = false := by
  let t := fun k => decide (∃ i, a.atSlot i=k ∧ c i=true)
  refine ⟨tag t 7,tag_lt _ _,?_,?_,?_⟩
  · intro i
    rw [tag_at _ _ _ (a.bound _)]
    apply Bool.eq_iff_iff.mpr
    simp only [t,decide_eq_true_eq]
    constructor
    · rintro ⟨j,hj,h⟩
      rwa [← a.one j i hj]
    · exact fun h => ⟨i,rfl,h⟩
  · rw [tag_at _ _ _ a.front]
    simp [t,a.left]
  · rw [tag_at _ _ _ a.back]
    simp [t,a.right]

theorem Frame.red_case {f : Nat → V} {g : Nat} (hg : Describes H f g)
    (a : Frame u v) {k : Nat} (h : has (reduced g u v) k = true) :
    ∃ i, a.atSlot i=k := by
  have z := a.zeros hg
  apply a.onto
  · by_cases hk : k<7
    · exact hk
    · rw [has_low (red_lt _ _ _) (by omega)] at h; contradiction
  · intro hk; rw [hk,z.1] at h; contradiction
  · intro hk; rw [hk,z.2] at h; contradiction

theorem Frame.contain {f : Nat → V} {g A : Nat} {c : Slot → Bool}
    (hg : Describes H f g) (a : Frame u v) (hc : Paint a A c) :
    reduced g u v &&& A = reduced g u v ↔
    ∀ i, has (reduced g u v) (a.atSlot i) = true → c i = true := by
  constructor
  · intro e i hi
    have he := congrArg (fun x => has x (a.atSlot i)) e
    simpa [has_inter, hi, hc i] using he
  · intro h
    apply same_bits
    intro k
    rw [has_inter]
    cases hk : has (reduced g u v) k with
    | false => rfl
    | true =>
      obtain ⟨i,rfl⟩ := a.red_case hg hk
      rw [hc i,h i hk]
      rfl

def Cohesive (H : Host V) (x : Window V) (c : Slot → Bool) : Prop :=
  ∀ (i j : Slot) (w : V), H (replace x i w) → H (replace x j w) → c i = c j

theorem Frame.same_side {f : Nat → V} {g A : Nat} {c : Slot → Bool}
    (hs : Symmetric H) (hg : Describes H f g) (a : Frame u v) (hc : Paint a A c)
    (hm : Cohesive H (a.word f) c) : mono A (reduced g u v) = true := by
  rw [mono,Bool.or_eq_true,beq_iff_eq,beq_iff_eq]
  by_cases h : ∃ i, has (reduced g u v) (a.atSlot i) = true ∧ c i = true
  · obtain ⟨i,hi,ci⟩ := h
    left
    apply (a.contain hg hc).mpr
    intro j hj
    exact (hm j i (f v) ((a.test hs hg j).mp hj) ((a.test hs hg i).mp hi)).trans ci
  · right
    apply same_bits
    intro k
    rw [has_inter]
    cases hk : has (reduced g u v) k with
    | false => simp [has]
    | true =>
      obtain ⟨i,rfl⟩ := a.red_case hg hk
      have he : c i = false := Bool.eq_false_iff.mpr fun e => h ⟨i,hk,e⟩
      rw [hc i,he]
      simp [has]

theorem Frame.support {f : Nat → V} {g A : Nat} {c : Slot → Bool}
    (hs : Symmetric H) (hg : Describes H f g) (a : Frame u v) (hc : Paint a A c)
    (hm : Cohesive H (a.word f) c) : valid g u v A = true :=
  by rw [valid,Bool.and_eq_true]; exact ⟨a.same_side hs hg hc hm,a.rev.same_side hs hg hc hm⟩

theorem Frame.moving (a : Frame u v) {A : Nat} {c : Slot → Bool}
    (hp : Paint a A c) (hv : has A v = false) (i : Slot) : Paint (a.slide i) (moved A v (a.atSlot i)) c := by
  intro j
  by_cases e : j=i
  · subst j
    change has (moved A v (a.atSlot i)) (if i=i then v else a.atSlot i) = c i
    rw [ite_eq_left rfl,moved,hp i]
    cases h : c i with
    | true => simp [has_bit,bit,Nat.shiftLeft_eq]
    | false => simpa using hv
  · change has (moved A v (a.atSlot i)) (if j=i then v else a.atSlot j) = c j
    rw [ite_eq_right e,moved]
    have hn : a.atSlot i ≠ a.atSlot j := fun h => e (a.one j i h.symm)
    split
    · have h := hp j
      simp [has_bit,bit,Nat.shiftLeft_eq,hn,(a.right j).symm] at h ⊢
      exact h
    · exact hp j

theorem Frame.side_ok {f : Nat → V} {g A : Nat} {c : Slot → Bool}
    (hs : Symmetric H) (hg : Describes H f g) (a : Frame u v)
    (hc : Paint a A c) (hv : has A v = false) (ha : H (a.word f)) (hm : Mark H (a.word f) c) :
    oneSide g u v A = true := by
  unfold oneSide
  apply List.all_eq_true.mpr
  intro k _
  cases hk : has (reduced g u v) k with
  | false => rfl
  | true =>
    obtain ⟨i,rfl⟩ := a.red_case hg hk
    have hy := (a.test hs hg i).mp hk
    have hy' : H ((a.slide i).word f) := by rw [a.slide_word]; exact hy
    have hxy : One (a.word f) ((a.slide i).word f) := by rw [a.slide_word]; exact One.replaced _ _ _
    exact (a.slide i).support hs hg (a.moving hc hv i)
      (fun _ _ _ h1 h2 => local_constraint hs ha hy' hxy hm h1 h2)

theorem Frame.approved {f : Nat → V} {g A : Nat} {c : Slot → Bool}
    (hs : Symmetric H) (hg : Describes H f g) (a : Frame u v)
    (hc : Paint a A c) (hu : has A u = false) (hv : has A v = false)
    (ha : H (a.word f)) (hm : Mark H (a.word f) c) :
    eligible true g u v A = true := by
  have hself : One (a.word f) (a.word f) := ⟨0,fun _ _ => rfl⟩
  have hj : Cohesive H (a.word f) c :=
    fun _ _ _ h1 h2 => local_constraint hs ha ha hself hm h1 h2
  have h1 := a.side_ok hs hg hc hv ha hm
  have h2 := a.rev.side_ok hs hg hc hu ha hm
  simp [eligible,hu,hv,a.support hs hg hc hj,h1,h2]

/-- The five-bit score directly on ordinary test functions, independent
of a choice of labels for the full seven positions. -/
def contained (c F : Slot → Bool) := ∀ i, F i = true → c i = true
def label (c F : Slot → Bool) :=
  if _h : ∀ i, F i = true → c i = true then weight5 F else weight5 c + weight5 F

def common5 (F G : Slot → Bool) := weight5 fun i => F i && G i

def localScore (e : Bool) (c F G : Slot → Bool) : Int :=
  if e then value ⟨weight5 c,label c F,label c G,common5 F G⟩
  else value ⟨0,weight5 F,weight5 G,common5 F G⟩

noncomputable def tests (H : Host V) (x : Window V) (w : V) : Slot → Bool := by
  classical
  exact fun i => decide (H (replace x i w))

noncomputable def memEdge (H : Host V) (x : Window V) : Bool := by
  classical
  exact decide (H x)

theorem memEdge_true (H : Host V) (x : Window V) : memEdge H x = true ↔ H x := by
  simp [memEdge]

theorem Frame.test_eq {f : Nat → V} {g : Nat} (hs : Symmetric H) (hg : Describes H f g)
    (a : Frame u v) : (has (reduced g u v) ∘ a.atSlot) = tests H (a.word f) (f v) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simpa [tests] using a.test hs hg i

theorem Frame.test_size {f : Nat → V} {g : Nat} (hs : Symmetric H) (hg : Describes H f g)
    (a : Frame u v) : size (reduced g u v) = weight5 (tests H (a.word f) (f v)) := by
  rw [a.pop (red_lt _ _ _) (a.zeros hg).1 (a.zeros hg).2,a.test_eq hs hg]

theorem Frame.both {f : Nat → V} {g : Nat} (hs : Symmetric H) (hg : Describes H f g)
    (a : Frame u v) : size (reduced g u v &&& reduced g v u) =
      common5 (tests H (a.word f) (f v)) (tests H (a.word f) (f u)) := by
  have small : reduced g u v &&& reduced g v u < 128 := Nat.lt_of_le_of_lt Nat.and_le_left (red_lt _ _ _)
  rw [a.pop small (by rw [has_inter,(a.zeros hg).1]; rfl)
         (by rw [has_inter,(a.zeros hg).2]; rfl)]
  rw [common5]
  apply congrArg weight5
  funext i
  have h := congrFun (a.test_eq hs hg) i
  have k := congrFun (a.rev.test_eq hs hg) i
  change has _ (a.atSlot i) = _
  rw [has_inter]
  congr 1

theorem Frame.code {f : Nat → V} {g A : Nat} {c : Slot → Bool}
    (hs : Symmetric H) (hg : Describes H f g) (a : Frame u v)
    (hc : Paint a A c) (ha : size A = weight5 c) :
    index A (reduced g u v) = label c (tests H (a.word f) (f v)) := by
  have h : reduced g u v &&& A = reduced g u v ↔
      ∀ i, tests H (a.word f) (f v) i = true → c i = true := by
    rw [← a.test_eq hs hg]
    exact a.contain hg hc
  unfold index label
  simp only [beq_iff_eq,a.test_size hs hg,ha,h]
  split <;> rfl

theorem Frame.score_in {f : Nat → V} {g : Nat} {c : Slot → Bool}
    (hs : Symmetric H) (hg : Describes H f g) (a : Frame u v)
    (hm : Mark H (a.word f) c) :
    localScore (memEdge H (a.word f)) c (tests H (a.word f) (f v)) (tests H (a.word f) (f u))
      ∈ options true g (u,v) := by
  have eg : has (neighbors g u) v = memEdge H (a.word f) := by
    apply Bool.eq_iff_iff.mpr
    rw [memEdge_true,← occupied_iff hs f a]
    exact iff_of_eq (congrArg (· = true) (hg _ a.front _ a.back))
  have hr := a.rev.test_size hs hg
  change size (reduced g v u) = weight5 (tests H (a.word f) (f u)) at hr
  simp only [options,eg,localScore]
  cases he : memEdge H (a.word f) with
  | false =>
    simp [a.test_size hs hg,hr,a.both hs hg]
  | true =>
    simp only [↓reduceIte]
    obtain ⟨A,ha,hc,hu,hv⟩ := a.encode c
    have hsA : size A = weight5 c := by
      rw [a.pop ha hu hv]
      exact congrArg weight5 (funext hc)
    have mk : A ∈ marks := (marks_spec ha).mpr (by rw [hsA]; exact hm.1)
    have app := a.approved hs hg hc hu hv ((memEdge_true _ _).mp he) hm
    apply List.mem_map.mpr
    refine ⟨A,List.mem_filter.mpr ⟨mk,app⟩,?_⟩
    rw [scored,hsA,a.code hs hg hc hsA,a.rev.code hs hg hc hsA,a.both hs hg]
    rfl

theorem value_flip (k i j w : Nat) : value ⟨k,i,j,w⟩ = value ⟨k,j,i,w⟩ := by
  unfold value
  split <;> try split
  all_goals grind

theorem localScore_flip (e : Bool) (c F G : Slot → Bool) :
    localScore e c F G = localScore e c G F := by
  have h : common5 F G = common5 G F :=
    congrArg weight5 (funext fun i => Bool.and_comm _ _)
  unfold localScore
  rw [h]
  split <;> exact value_flip _ _ _ _

noncomputable def rawScore (H : Host V) (C : Window V → Slot → Bool)
    (f : Nat → V) (p : Pair) : Int :=
  let x := f ∘ skip p.1 p.2
  localScore (memEdge H x) (C x) (tests H x (f p.2)) (tests H x (f p.1))

theorem rawScore_flip (H : Host V) (C : Window V → Slot → Bool) (f : Nat → V)
    (u v : Nat) : rawScore H C f (u,v) = rawScore H C f (v,u) := by
  have h : skip u v = skip v u := by
    funext i; simp [skip,Nat.min_comm,Nat.max_comm]
  simp only [rawScore,h]
  exact localScore_flip _ _ _ _

theorem pairs_mem {p : Pair} : p ∈ pairs ↔ p.1 < p.2 ∧ p.2 < 7 := by
  constructor
  · have h : pairs.all (fun q => decide (q.1<q.2 ∧ q.2<7)) = true := by decide +kernel
    exact fun hp => of_decide_eq_true (List.all_eq_true.mp h p hp)
  · intro h
    have b : ∀ x y : Seven, x.val < y.val → (x.val,y.val) ∈ pairs := by decide +kernel
    exact b ⟨p.1,by omega⟩ ⟨p.2,h.2⟩ h.1

def ordered (x y : Nat) : Pair := if x<y then (x,y) else (y,x)
def rearr (p : Perm7) (q : Pair) := ordered (p.num q.1) (p.num q.2)

theorem nodup_of_injective {α β : Type} {l : List α} {f : α → β} (hl : l.Nodup)
    (hf : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hl
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hn (fun i hi j hj => hf i (.tail _ hi) j (.tail _ hj))⟩
    intro h
    obtain ⟨b,hb,hf'⟩ := List.mem_map.mp h
    exact ha ((hf b (.tail _ hb) a (.head _) hf') ▸ hb)

theorem perm_sum_int {l t : List Int} (h : l.Perm t) : l.sum = t.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih ij => exact ih.trans ij

theorem pairs_rearr (p : Perm7) : (pairs.map (rearr p)).Perm pairs := by
  have nd : pairs.Nodup := by decide +kernel
  have hn : (pairs.map (rearr p)).Nodup := by
    apply nodup_of_injective nd
    intro i hi j hj he
    obtain ⟨h1,h2⟩ := pairs_mem.mp hi
    obtain ⟨h3,h4⟩ := pairs_mem.mp hj
    have h : (p.num i.1=p.num j.1 ∧ p.num i.2=p.num j.2) ∨
             (p.num i.1=p.num j.2 ∧ p.num i.2=p.num j.1) := by
      unfold rearr ordered at he
      split at he <;> split at he <;> simp at he <;> grind
    rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Prod.ext (p.one _ (by omega) _ (by omega) ha) (p.one _ h2 _ h4 hb)
    · have hx := p.one i.1 (by omega) _ h4 ha
      have hy := p.one _ h2 j.1 (by omega) hb
      omega
  apply (List.perm_ext_iff_of_nodup hn nd).mpr
  intro q
  rw [List.mem_map,pairs_mem]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨h1,h2⟩ := pairs_mem.mp ha
    have hx := p.bound a.1 (by omega)
    have hy := p.bound _ h2
    have hn : p.num a.1 ≠ p.num a.2 := fun e => (Nat.ne_of_lt h1) (p.one _ (by omega) _ h2 e)
    unfold rearr ordered
    split <;> simp only <;> omega
  · rintro ⟨h1,h2⟩
    obtain ⟨x,hx,ex⟩ := p.onto q.1 (by omega)
    obtain ⟨y,hy,ey⟩ := p.onto _ h2
    have he : x ≠ y := by intro h; subst y; omega
    by_cases hxy : x<y
    · exact ⟨(x,y),pairs_mem.mpr ⟨hxy,hy⟩,by simp [rearr,ordered,ex,ey,h1]⟩
    · exact ⟨(y,x),pairs_mem.mpr ⟨by omega,hx⟩,
        by simp [rearr,ordered,ex,ey,show ¬q.2<q.1 by omega]⟩

theorem seven_score (hs : Symmetric H) {C : Window V → Slot → Bool}
    (hm : ∀ x, Mark H x (C x)) (f : Nat → V) :
    (pairs.map (rawScore H C f)).sum ≤ (target : Int) := by
  obtain ⟨g,⟨e,eb,es,ep⟩,good⟩ := every_seven_point_graph _ (occupied_simple H f)
  let p : Perm7 := ⟨e,eb,es,fun i hi j hj => (ep i hi j hj).1⟩
  have hg : Describes H (f ∘ p.num) g := by
    intro i hi j hj
    rw [(ep i hi j hj).2]
    by_cases hn : i=j
    · subst j; rw [(occupied_simple _ _).1,(occupied_simple _ _).1]
    let a := standard hi hj hn
    apply Bool.eq_iff_iff.mpr
    rw [occupied_iff hs f (a.along p),occupied_iff hs _ a]
    rfl
  rw [← perm_sum_int ((pairs_rearr p).map (rawScore H C f)),List.map_map]
  apply good
  intro q hq
  obtain ⟨hij,hj⟩ := pairs_mem.mp hq
  have hi : q.1<7 := by omega
  let u := p.num q.1
  let v := p.num q.2
  have ne : u ≠ v := fun h => (Nat.ne_of_lt hij) (p.one _ hi _ hj h)
  obtain ⟨a,ha⟩ := original p (standard (p.bound _ hi) (p.bound _ hj) ne) hi hj
  have eq : a.word (f ∘ p.num) = f ∘ skip u v := funext fun i => congrArg f (ha i)
  have out := a.score_in hs hg (hm _)
  rw [eq] at out
  change rawScore H C f (ordered u v) ∈ _
  have hs' : rawScore H C f (u,v) ∈ options true g q := out
  unfold ordered
  split
  · exact hs'
  · rw [rawScore_flip]; exact hs'

#print axioms seven_score

end TightTuran.Five
