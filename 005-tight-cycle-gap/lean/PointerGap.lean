import BoundedGap

/-!
# A length-uniform positive excess for partite tight cycles

AI-assisted research. Uses the exact finite-host definitions from TightCycles.
The two local dependencies are pinned by SHA-256 in the clean rebuild script.
An unordered random face rule produces a weighted count of cyclic words;
counting how many jumps occur in each sweep encodes the whole word given one
initial register. An elementary binomial gap, collision control and Jensen's
inequality turn this into ordinary finite simple witnesses at all long lengths.
-/

-- PART: PCoord
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Ptr

variable {I W B : Type} [Fintype W] [DecidableEq W] [Fintype B] [Nonempty B]

theorem independent (D : Finset I) (j : I → W) (P : I → B → Prop)
    (hj : Set.InjOn j ↑D) :
    vol (fun s : W → B => ∀ i ∈ D, P i (s (j i))) =
      ∏ i ∈ D, vol (P i) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [vol,ind,av_const]
  | @insert i D hi ih =>
    let Q := fun s : W → B => ∀ k ∈ D, P k (s (j k))
    have hh : Flat (j i) Q := by
      intro s b
      have hn (k : I) (hk : k ∈ D) : j k ≠ j i := by
        intro he
        have he' := hj (mem_insert_of_mem hk) (mem_insert_self ..) he
        exact hi (he' ▸ hk)
      unfold Q
      exact forall_congr' fun k => forall_congr' fun hk => by rw [update_of_ne (hn k hk)]
    have hd : vol Q = ∏ k ∈ D, vol (P k) := ih (hj.mono (by
      intro k hk; exact mem_insert_of_mem hk))
    simp only [forall_mem_insert,prod_insert hi]
    rw [vol_line (fun s => P i (s (j i))) hh,← hd]
    simp only [deg,update_self,mul_av,vol]

omit [DecidableEq W] in
theorem one_of [Fintype I] (P : I → W → Prop)
    (hu : ∀ i j w, P i w → P j w → i = j) :
    vol (fun w => ∃ i, P i w) = ∑ i, vol (P i) := by
  unfold vol
  rw [← av_sum (fun w i => ind (P i w))]
  apply av_eq
  intro w
  by_cases h : ∃ i, P i w
  · rw [ind_yes h]
    obtain ⟨i,hi⟩ := h
    rw [sum_eq_single i]
    · exact (ind_yes hi).symm
    · exact fun j _ hji => ind_no (fun hj => hji (hu j i w hj hi))
    · simp
  · push Not at h
    simp only [ind_no (not_exists.mpr h),ind_no (h _),sum_const_zero]

section
variable {r M : ℕ} [NeZero r] [NeZero M] {X : Type}

def code (D : Finset X) (a : X) : Fin r :=
  if h : D.card + 1 = r then
    let e : Option D ≃ Fin r := Fintype.equivOfCardEq (by simp [h])
    e (if ha : a ∈ D then some (⟨a,ha⟩ : D) else none)
  else 0

theorem code_blank {D : Finset X} {a b : X} (ha : a ∉ D) (hb : b ∉ D) :
    code (r := r) D a = code D b := by simp [code,ha,hb]

theorem code_inj {S : Finset X} (hS : S.card = r)
    {a b x : X} (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ S)
    (he : code (r := r) (S.erase x) a = code (S.erase x) b) : a = b := by
  have hd : (S.erase x).card + 1 = r := (card_erase_add_one hx).trans hS
  simp only [code,dite_eq_left hd,Equiv.apply_eq_iff_eq,mem_erase,ha,hb,and_true] at he
  split_ifs at he
  · simpa only [Option.some.injEq,Subtype.mk.injEq] using he
  · rename_i h₁ h₂
    exact (not_not.mp h₁).trans (not_not.mp h₂).symm

abbrev Paint (X : Type) (r : ℕ) := Finset X → Fin r
abbrev Coin (M r : ℕ) := Fin M × Fin r
abbrev Outcome (X : Type) (M r : ℕ) := Paint X r × (Finset X → Coin M r)

def fair (S : Finset X) (l : Paint X r) (x : X) :=
  ∀ a ∈ S, l (S.erase a) = code (S.erase a) x

def blanks (S : Finset X) (l : Paint X r) :=
  ∀ a ∈ S, l (S.erase a) = code (S.erase a) a

def rare (c : Coin M r) := c.1 = 0
def plain (c : Coin M r) := c.1 ≠ 0 ∧ c.2 = 0

def game (w : Outcome X M r) (S : Finset X) :=
  (rare (w.2 S) ∧ blanks S w.1) ∨
  (plain (w.2 S) ∧ ∃ x ∈ S, fair S w.1 x)

theorem rare_mass : vol (rare (M := M) (r := r)) = 1 / M := by
  rw [vol_prod]
  simp only [rare,vol,av_const]
  simpa only [vol,Fintype.card_fin] using (vol_point (0 : Fin M))

theorem plain_mass : vol (plain (M := M) (r := r)) =
    (1 - 1/(M:ℝ)) * (1/(r:ℝ)) := by
  rw [vol_prod]
  have h (c : Fin M) : vol (fun d : Fin r => plain (c,d)) =
      (1 - ind (c = 0)) * (1/(r:ℝ)) := by
    by_cases hc : c = 0
    · simp [plain,hc,vol,ind,av_const]
    · simpa [plain,hc,ind] using (vol_point (0 : Fin r))
  simp_rw [h]
  rw [av_mul,av_sub,av_const]
  have hz : av (fun c : Fin M => ind (c = 0)) = 1 / M := by
    simpa only [vol,Fintype.card_fin] using (vol_point (0 : Fin M))
  rw [hz]

end
end Tight.Ptr

-- PART: PMargin
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Ptr

variable {I W X : Type} {r M : ℕ}

theorem separate [Fintype I] [Fintype W] (P : I → Prop) (Q : W → Prop) :
    vol (fun z : I × W => Q z.2 ∧ P z.1) = vol Q * vol P := by
  simp only [vol,av_prod,ind_and,mul_av,av_mul]

theorem split_vol [Fintype I] (P Q : I → Prop) (h : ∀ i, P i → Q i → False) :
    vol (fun z => P z ∨ Q z) = vol P + vol Q := by
  unfold vol
  rw [← av_add]
  apply av_eq
  intro i
  by_cases hp : P i
  · simp [ind,hp,show ¬ Q i from h i hp]
  · simp [ind,hp]

theorem erase_injective (S : Finset X) : Set.InjOn S.erase ↑S := by
  intro x hx y _ he
  by_contra hn
  have ha : x ∈ S.erase y := mem_erase.mpr ⟨hn,hx⟩
  rw [← he] at ha
  exact notMem_erase _ _ ha

def base (r : ℕ) := (1 / (r:ℝ)) ^ r

variable [NeZero r] [NeZero M] [Fintype X]

theorem fixed_faces {S : Finset X} (hs : S.card = r) (b : X → Fin r) :
    vol (fun l : Paint X r => ∀ a ∈ S, l (S.erase a) = b a) = base r := by
  rw [independent S S.erase (fun i x => x = b i) (erase_injective S)]
  simp only [vol_point,Fintype.card_fin,prod_const,hs,base]

theorem plain_face_mass {S : Finset X} (hs : S.card = r) :
    vol (fun l : Paint X r => ∃ x ∈ S, fair S l x) = (r:ℝ) * base r := by
  let P (x : S) (l : Paint X r) := fair S l x.val
  have hu (x y : S) (l : Paint X r) (hx : P x l) (hy : P y l) : x = y :=
    Subtype.ext (code_inj hs x.property y.property x.property
      ((hx _ x.property).symm.trans (hy _ x.property)))
  have he (l : Paint X r) : (∃ x ∈ S, fair S l x) ↔ ∃ x, P x l := by
    exact ⟨fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩,fun ⟨x,h⟩ => ⟨x,x.property,h⟩⟩
  have hv (x : S) : vol (P x) = base r :=
    fixed_faces hs (fun a => code (S.erase a) x.val)
  rw [vol_eq he,one_of P hu]
  simp only [hv,sum_const,card_univ,Fintype.card_coe,hs,nsmul_eq_mul]

theorem marginal {S : Finset X} (hs : S.card = r) :
    vol (fun w : Outcome X M r => game w S) = base r := by
  let P (w : Outcome X M r) := rare (w.2 S) ∧ blanks S w.1
  let Q (w : Outcome X M r) := plain (w.2 S) ∧ ∃ x ∈ S, fair S w.1 x
  have h (w : Outcome X M r) (h₁ : P w) (h₂ : Q w) := h₂.1.1 h₁.1
  have hb : vol (blanks (r := r) S) = base r :=
    fixed_faces hs (fun a => code (S.erase a) a)
  have hp : vol P = (1 / M) * base r := by
    unfold P
    rw [separate (blanks (r := r) S) (fun c : Finset X → Coin M r => rare (c S)),vol_eval,rare_mass,hb]
  have hq : vol Q = ((1 - 1/(M:ℝ)) * (1/(r:ℝ))) * ((r:ℝ) * base r) := by
    unfold Q
    rw [separate (fun l : Paint X r => ∃ x ∈ S, fair S l x) (fun c : Finset X → Coin M r => plain (c S)),vol_eval,
      plain_mass,plain_face_mass hs]
  change vol (fun w => P w ∨ Q w) = _
  rw [split_vol P Q h,hp,hq]
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  field_simp
  ring

end Tight.Ptr

-- PART: PGeo
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Ptr

variable {q r : ℕ} {X : Type} {f : Pos q r → X}

def point (f : Pos q r → X) (i : Pos q r) (a : Fin r) := f (row i a)
def wall (f : Pos q r → X) (i : Pos q r) (a : Fin r) :=
  (region f i).erase (point f i a)
def slots (q r : ℕ) : Finset (Pos q r × Fin r) :=
  univ.filter fun p => p.2 ≠ (prv p.1).2

theorem point_mem (f : Pos q r → X) (i : Pos q r) (a : Fin r) :
    point f i a ∈ region f i := mem_image_of_mem f (row_mem _ _)

theorem point_ex {i : Pos q r} {x : X} (hx : x ∈ region f i) :
    ∃ a, point f i a = x := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact ⟨j.2,congrArg _ (row_of_mem hj)⟩

theorem seam (hf : Injective f) (i : Pos q r) :
    wall f i i.2 = wall f (nxt i) i.2 := by
  have h : row i i.2 = i := row_of_mem (seg_self _)
  unfold wall point
  rw [region_erase hf,region_erase hf,h]
  have he := right_eq i
  unfold right left rim at he
  rw [prv_nxt] at he
  rw [he]

theorem same_code [NeZero r] (hf : Injective f) (i : Pos q r) (a : Fin r) :
    code (r := r) (wall f i i.2) (point f i a) =
    code (wall f (nxt i) i.2) (point f (nxt i) a) := by
  by_cases ha : a = i.2
  · subst a
    rw [seam hf]
    apply code_blank
    · rw [← seam hf]
      exact notMem_erase _ _
    · exact notMem_erase _ _
  · rw [seam hf,point,point,row_move i a ha]

theorem seam_injective [NeZero r] (hf : Injective f)
    (i : Pos q r) {a b : Fin r}
    (he : code (r := r) (wall f i i.2) (point f i a) =
      code (wall f (nxt i) i.2) (point f (nxt i) b)) : a = b := by
  rw [← same_code hf i b] at he
  exact row_inj i (hf (code_inj (region_card hf i) (point_mem f i a)
    (point_mem f i b) (point_mem f i i.2) he))

theorem slots_card (q r : ℕ) : (slots q r).card = q*r*(r-1) := by
  have h (i : Pos q r) : (∑ a : Fin r, if a ≠ (prv i).2 then 1 else 0) = r-1 := by
    have he : univ.filter (fun a : Fin r => a ≠ (prv i).2) =
        univ.erase (prv i).2 := by ext a; simp
    rw [← sum_filter,he]
    simp [card_erase_of_mem (mem_univ (prv i).2)]
  unfold slots
  rw [card_filter,Fintype.sum_prod_type]
  simp only [h,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Pos,Fintype.card_prod,Fintype.card_fin]

theorem slots_injective (hr : 3 ≤ r) (hq : 2 ≤ q) (hf : Injective f) :
    Set.InjOn (fun p : Pos q r × Fin r => wall f p.1 p.2) ↑(slots q r) := by
  rintro ⟨i,a⟩ hi ⟨j,b⟩ hj he
  have ha : a ≠ (prv i).2 := (mem_filter.mp hi).2
  have hb : b ≠ (prv j).2 := (mem_filter.mp hj).2
  change wall f i a = wall f j b at he
  by_cases hij : i = j
  · subst j
    exact Prod.ext rfl (row_inj i (hf
      (erase_injective _ (point_mem f i a) (point_mem f i b) he)))
  unfold wall point at he
  rw [region_erase hf,region_erase hf] at he
  have he' := image_injective hf he
  have hs : (segment i).erase (row i a) ⊆ segment j :=
    he'.subset.trans (erase_subset _ _)
  rcases share_tip (by omega) hq hij (row_mem _ _) hs with ⟨_,hn⟩|⟨hx,_⟩
  · have ht : (segment j).erase (row j b) ⊆ segment i :=
      he'.symm.subset.trans (erase_subset _ _)
    rcases share_tip (by omega) hq (Ne.symm hij) (row_mem _ _) ht with ⟨_,hk⟩|⟨hy,_⟩
    · exact (nxt_two hr i ((congrArg nxt hn).trans hk)).elim
    · exact (hb (congrArg Prod.snd hy)).elim
  · exact (ha (congrArg Prod.snd hx)).elim

end Tight.Ptr

-- PART: PArrange
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Ptr

variable {q r M : ℕ} {X : Type}

abbrev Word (q r : ℕ) := Pos q r → Fin r
def jump (z : Word q r) (i : Pos q r) := z i ≠ z (prv i)
def fits (z : Word q r) := ∀ i, jump z i → z (prv i) = (prv i).2 ∧ z i = i.2
def targets (z : Word q r) (i : Pos q r) (a : Fin r) :=
  if jump z i then a else z i

variable [NeZero r] [NeZero M]
def coins (z : Word q r) (i : Pos q r) : Coin M r → Prop :=
  if jump z i then rare else plain

def demand (f : Pos q r → X) (z : Word q r) (w : Outcome X M r) :=
  (∀ i, coins z i (w.2 (region f i))) ∧
  (∀ p ∈ slots q r, w.1 (wall f p.1 p.2) = code (wall f p.1 p.2)
    (point f p.1 (targets z p.1 p.2)))

def link (f : Pos q r → X) (w : Outcome X M r) (i : Pos q r) (u : Fin r) :=
  (rare (w.2 (region f i)) ∨ plain (w.2 (region f i))) ∧
  (rare (w.2 (region f i)) → u = i.2) ∧
  ∀ a, w.1 (wall f i a) = code (wall f i a)
    (point f i (if rare (w.2 (region f i)) then a else u))

theorem link_ex {f : Pos q r → X} {w : Outcome X M r} {i : Pos q r}
    (h : game w (region f i)) : ∃ u, link f w i u := by
  rcases h with ⟨hr,hb⟩|⟨hp,x,hx,ha⟩
  · refine ⟨i.2,Or.inl hr,fun _ => rfl,fun a => ?_⟩
    rw [ite_eq_left hr]
    exact hb _ (point_mem _ _ _)
  · obtain ⟨u,hu⟩ := point_ex hx
    have hn : ¬ rare (w.2 (region f i)) := hp.1
    refine ⟨u,Or.inr hp,fun h => (hn h).elim,fun a => ?_⟩
    rw [ite_eq_right hn,hu]
    exact ha _ (point_mem _ _ _)

theorem linked {f : Pos q r → X} {w : Outcome X M r} {z : Word q r}
    (hf : Injective f) (h : ∀ i, link f w i (z i)) (i : Pos q r) :
    z (prv i) = if rare (w.2 (region f i)) then (prv i).2 else z i := by
  have hout : w.1 (wall f (prv i) (prv i).2) =
      code (wall f (prv i) (prv i).2) (point f (prv i) (z (prv i))) := by
    rw [(h (prv i)).2.2]
    split
    · rename_i hr; rw [(h _).2.1 hr]
    · rfl
  apply seam_injective hf (prv i)
  rw [← hout,seam hf,nxt_prv,(h i).2.2]

theorem witness {f : Pos q r → X} {w : Outcome X M r}
    (hr : 3 ≤ r) (hf : Injective f) (h : ∀ i, game w (region f i)) :
    ∃ z : {z : Word q r // fits z}, demand f z.val w := by
  choose z hz using fun i => link_ex (h i)
  have hj (i) : jump z i ↔ rare (w.2 (region f i)) := by
    have he := linked hf hz i
    unfold jump
    split at he
    · rename_i hrare
      rw [he,(hz i).2.1 hrare]
      have hne : i.2 ≠ (prv i).2 := by
        have hu := cycSucc_ne (by omega : 2 ≤ r) (prv i).2
        change (nxt (prv i)).2 ≠ _ at hu
        rwa [nxt_prv] at hu
      exact iff_of_true hne hrare
    · rename_i hn
      exact iff_of_false (not_not.mpr he.symm) hn
  have hfit : fits z := by
    intro i hi
    have ht := (hj i).mp hi
    exact ⟨(linked hf hz i).trans (ite_eq_left ht),(hz i).2.1 ht⟩
  refine ⟨⟨z,hfit⟩,?_,?_⟩
  · intro i
    change coins z i _
    unfold coins
    split
    · rename_i hi; exact (hj _).mp hi
    · rename_i hi; exact (hz i).1.resolve_left (fun ht => hi ((hj i).mpr ht))
  · rintro ⟨i,a⟩ _
    change w.1 (wall f i a) = code (wall f i a) (point f i (targets z i a))
    rw [targets,hj]
    exact (hz i).2.2 a

end Tight.Ptr

-- PART: PWeight
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Ptr

variable {q r M : ℕ} {X : Type}

def marks (z : Word q r) (j : Fin q) : Finset (Fin r) :=
  univ.filter fun a => jump z (j,a)
def count (z : Word q r) := ∑ j, (marks z j).card
def ratio (M r : ℕ) := (r:ℝ)/(M-1 : ℝ)
def series (q r : ℕ) (β : ℝ) :=
  ∑ z : {z : Word q r // fits z}, β ^ count z.val

theorem jump_product (z : Word q r) (β : ℝ) :
    (∏ i, if jump z i then β else 1) = β ^ count z := by
  rw [Fintype.prod_prod_type]
  simp only [← prod_filter,prod_const,marks,count,← prod_pow_eq_pow_sum]

variable [NeZero M] [NeZero r]

theorem coin_unit (hm : 2 ≤ M) (z : Word q r) (i : Pos q r) :
    vol (coins (M := M) z i) = ((1 - 1/(M:ℝ)) * (1/(r:ℝ))) *
      (if jump z i then ratio M r else 1) := by
  have hm' : (2:ℝ) ≤ M := by exact_mod_cast hm
  have hr : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  unfold coins
  split
  · rw [rare_mass,ratio]
    have h₁ : (M:ℝ)-1 ≠ 0 := by linarith
    field_simp
  · rw [plain_mass,mul_one]

omit [NeZero M] in
theorem block_unit (hm : 2 ≤ M) :
    ((1 - 1/(M:ℝ)) * (1/(r:ℝ))) * (1/(r:ℝ))^(r-1) =
      base r / (1 + ratio M r/r) := by
  have hm' : (2:ℝ) ≤ M := by exact_mod_cast hm
  have hr : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have h : 1 - 1/(M:ℝ) = 1 / (1 + ratio M r/r) := by
    unfold ratio
    have h₁ : (M:ℝ)-1 ≠ 0 := by linarith
    have h₂ : 0 < (M:ℝ)-1 := by linarith
    have h₃ : 0 < 1 + (r:ℝ)/(M-1)/r := by positivity
    field_simp
    ring
  rw [mul_assoc,← pow_succ',Nat.sub_add_cancel (NeZero.pos r),h,base]
  ring

variable [Fintype X] {f : Pos q r → X}
theorem cost (hr : 3 ≤ r) (hq : 2 ≤ q) (hm : 2 ≤ M) (hf : Injective f)
    (z : Word q r) :
    vol (demand (M := M) f z) =
      (base r / (1 + ratio M r/r))^(q*r) * ratio M r ^ count z := by
  have hd : Set.InjOn (region f) ↑(univ : Finset (Pos q r)) := by
    intro i _ j _ h
    by_contra hn
    exact region_ne (by omega) hq hf hn h.subset
  have hv : vol (fun c : Finset X → Coin M r => ∀ i, coins z i (c (region f i))) =
      ((1 - 1/(M:ℝ)) * (1/(r:ℝ)))^(q*r) * ratio M r ^ count z := by
    have h := independent univ (region f) (coins (M := M) z) hd
    simpa only [mem_univ,forall_const,mul_pow,coin_unit hm,prod_mul_distrib,prod_const,
      card_univ,Fintype.card_prod,Fintype.card_fin,Pos,jump_product] using h
  let W := fun p : Pos q r × Fin r => wall f p.1 p.2
  let b := fun p : Pos q r × Fin r => code (r := r) (W p)
    (point f p.1 (targets z p.1 p.2))
  let P := fun l : Paint X r => ∀ p ∈ slots q r, l (W p) = b p
  have hp : vol P = (1 / (r:ℝ))^(q*r*(r-1)) := by
    unfold P
    rw [independent _ W (fun i x => x = b i) (slots_injective hr hq hf)]
    simp only [vol_point,Fintype.card_fin,prod_const,slots_card]
  unfold demand
  rw [separate P (fun c : Finset X → Coin M r => ∀ i, coins z i (c (region f i))),hv,hp,
    Nat.mul_comm (q*r) (r-1),pow_mul _ (r-1) (q*r),← block_unit hm,
    mul_pow _ ((1/(r:ℝ))^(r-1))]
  ac_rfl

theorem injective_upper (hr : 3 ≤ r) (hq : 2 ≤ q) (hm : 2 ≤ M) (hf : Injective f) :
    vol (fun w : Outcome X M r => ∀ i, game w (region f i)) ≤
      (base r / (1 + ratio M r/r))^(q*r) * series q r (ratio M r) := by
  let A := fun z : {z : Word q r // fits z} => demand (M := M) f z.val
  apply (vol_mono (Q := fun w => ∃ z, A z w) (fun w h => witness hr hf h)).trans
  apply (vol_union A).trans_eq
  simp only [A,cost hr hq hm hf,series,mul_sum]

end Tight.Ptr

-- PART: PTrack
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Ptr

variable {q r : ℕ} {z : Word q r}

def prefixMarks (z : Word q r) (j : Fin q) (k : ℕ) :=
  (marks z j).filter fun a => a.val < k

theorem advance (h : fits z) (i : Pos q r) :
    (z i).val ≡ (z (prv i)).val + (if jump z i then 1 else 0) [MOD r] := by
  split
  · rename_i hj
    obtain ⟨ha,hb⟩ := h i hj
    rw [ha,hb]
    have he : (cycSucc (prv i).2).val = i.2.val := by
      change (nxt (prv i)).2.val = _
      rw [nxt_prv]
    rw [cycSucc_val] at he
    split at he
    · rw [he]
    · rename_i hn
      have hk : (prv i).2.val + 1 = r := by omega
      rw [← he,hk]
      simp [Nat.ModEq]
  · rename_i hn
    have he : z i = z (prv i) := not_not.mp hn
    rw [he,add_zero]

theorem prefix_next (z : Word q r) (j : Fin q) (k : ℕ) (hk : k < r) :
    (prefixMarks z j (k+1)).card = (prefixMarks z j k).card +
      if jump z (j,⟨k,hk⟩) then 1 else 0 := by
  let a : Fin r := ⟨k,hk⟩
  have hsplit (b : Fin r) : b.val < k+1 ↔ b = a ∨ b.val < k := by
    have he : b = a ↔ b.val = k := Fin.ext_iff
    rw [he]; omega
  by_cases hj : jump z (j,a)
  · have hh : prefixMarks z j (k+1) = insert a (prefixMarks z j k) := by
      ext b
      by_cases he : b = a
      · subst b; simp [prefixMarks,marks,hj,a]
      · simp [prefixMarks,hsplit,he]
    have ha : a ∉ prefixMarks z j k := by
      simp [prefixMarks,a]
    change _ = _ + (if jump z (j,a) then 1 else 0)
    rw [hh,card_insert_of_notMem ha,ite_eq_left hj]
  · have hh : prefixMarks z j (k+1) = prefixMarks z j k := by
      ext b
      by_cases he : b = a
      · subst b; simp [prefixMarks,marks,hj]
      · simp [prefixMarks,hsplit,he]
    change _ = _ + (if jump z (j,a) then 1 else 0)
    rw [hh,ite_eq_right hj,add_zero]

variable [NeZero r]
def prior (j : Fin q) (r k : ℕ) [NeZero r] : Pos q r :=
  if h : k < r then prv (j,⟨k,h⟩) else prv (cycSucc j,0)

def initial (z : Word q r) (j : Fin q) := z (prv (j,0))

theorem prior_succ (j : Fin q) (k : ℕ) (hk : k < r) :
    prior j r (k+1) = (j,⟨k,hk⟩) := by
  conv_rhs => rw [← prv_nxt (j,⟨k,hk⟩)]
  unfold prior nxt
  by_cases hl : k+1 < r
  · simp [hl,cycSucc]
  · simp [hl,cycSucc]

theorem trajectory (h : fits z) (j : Fin q) (k : ℕ) (hk : k ≤ r) :
    (z (prior j r k)).val ≡ (initial z j).val + (prefixMarks z j k).card [MOD r] := by
  induction k with
  | zero =>
    have h₀ : 0 < r := NeZero.pos _
    simp [prior,initial,prefixMarks,h₀,Nat.ModEq]
  | succ k ih =>
    have hk' : k < r := hk
    have hu := ih (Nat.le_of_lt hk')
    rw [prior,dite_eq_left hk'] at hu
    rw [prior_succ j k hk',prefix_next z j k hk',← Nat.add_assoc]
    exact (advance h _).trans (hu.add_right _)

theorem move_block (h : fits z) (j : Fin q) :
    (initial z (cycSucc j)).val ≡ (initial z j).val + (marks z j).card [MOD r] := by
  have he : prefixMarks z j r = marks z j := by ext a; simp [prefixMarks]
  have hh := trajectory h j r le_rfl
  rw [he,prior,dite_eq_right (lt_irrefl _)] at hh
  exact hh

theorem shift_marks (h : fits z) (j : Fin q) :
    marks z j = (range (marks z j).card).image
      (fun k => (⟨((initial z j).val+k+1)%r,Nat.mod_lt _ (NeZero.pos _)⟩ : Fin r)) := by
  refine eq_of_subset_of_card_le ?_ (card_image_le.trans_eq (card_range _))
  intro a ha
  have hj : jump z (j,a) := (mem_filter.mp ha).2
  have hk : (prefixMarks z j a.val).card < (marks z j).card := by
    apply card_lt_card
    exact (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨a,ha,fun hu => (lt_irrefl a.val) (mem_filter.mp hu).2⟩
  apply mem_image.mpr
  refine ⟨_,mem_range.mpr hk,Fin.ext ?_⟩
  have hp := trajectory h j a.val a.isLt.le
  rw [prior,dite_eq_left a.isLt] at hp
  have ht := advance h (j,a)
  rw [ite_eq_left hj,(h _ hj).2] at ht
  have hh := ht.trans (hp.add_right 1)
  exact (Nat.mod_modEq _ _).trans hh.symm |>.eq_of_lt_of_lt
    (Nat.mod_lt _ (NeZero.pos _)) a.isLt

end Tight.Ptr

-- PART: PEncode
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Ptr

variable {q r : ℕ} {z w : Word q r}

abbrev Profile (q r : ℕ) := Fin q → Fin (r+1)
def profile (z : Word q r) : Profile q r :=
  fun j => ⟨(marks z j).card,by
    have h := card_le_univ (marks z j)
    rw [Fintype.card_fin] at h
    omega⟩
def number (k : Profile q r) := ∑ j, (k j).val
def returnMass (r : ℕ) (β : ℝ) (t : ℕ) := if r ∣ t then β^t else 0
def mass (q r : ℕ) (β : ℝ) := ∑ k : Profile q r, returnMass r β (number k)

theorem returnMass_nn {β : ℝ} (hβ : 0 ≤ β) (r t : ℕ) : 0 ≤ returnMass r β t := by
  unfold returnMass; split <;> positivity

theorem mod_sum (s : Finset (Fin q)) (a b : Fin q → ℕ)
    (h : ∀ j, a j ≡ b j [MOD r]) : (∑ j ∈ s, a j) ≡ (∑ j ∈ s, b j) [MOD r] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert j s hj ih => rw [sum_insert hj,sum_insert hj]; exact (h j).add ih

variable [NeZero r]
theorem divisible (h : fits z) : r ∣ count z := by
  let a := fun j => (initial z j).val
  let s := Equiv.ofBijective (cycSucc (q := q))
    (Finite.injective_iff_bijective.mp (fun _ _ h => cycSucc_inj h))
  have hu := mod_sum univ (fun j => a (s j)) (fun j => a j + (marks z j).card)
      (r := r) (move_block h)
  rw [s.sum_comp a,sum_add_distrib] at hu
  have hw : (∑ j, a j) + 0 ≡ (∑ j, a j) + count z [MOD r] := by
    rw [add_zero]
    exact hu
  exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.rfl.add_left_cancel hw).symm)

variable [NeZero q]
def encode (z : {z : Word q r // fits z}) : Fin r × Profile q r :=
  (initial z.val 0,profile z.val)

theorem determined (h : fits z) (g : fits w) (hi : initial z 0 = initial w 0)
    (he : profile z = profile w) : z = w := by
  have hk (j) : (marks z j).card = (marks w j).card := congrArg Fin.val (congrFun he j)
  have hs (j) (hj : initial z j = initial w j) :
      initial z (cycSucc j) = initial w (cycSucc j) := by
    have hu := move_block h j
    rw [hj,hk j] at hu
    exact Fin.ext ((hu.trans (move_block g j).symm).eq_of_lt_of_lt
      (Fin.isLt _) (Fin.isLt _))
  have ha := cyc_closed (fun j => initial z j = initial w j) hs hi
  have hb (j) : marks z j = marks w j := by
    rw [shift_marks h j,hk j,ha j]
    exact (shift_marks g j).symm
  have hc (i : Pos q r) : z (prv i) = w (prv i) := by
    have hu := trajectory h i.1 i.2.val i.2.isLt.le
    have hv := trajectory g i.1 i.2.val i.2.isLt.le
    rw [ha i.1,prefixMarks,hb i.1,prior,dite_eq_left i.2.isLt] at hu
    rw [prior,dite_eq_left i.2.isLt] at hv
    exact Fin.ext ((hu.trans hv.symm).eq_of_lt_of_lt (Fin.isLt _) (Fin.isLt _))
  funext i
  simpa only [prv_nxt] using hc (nxt i)

theorem encode_inj : Injective (encode (q := q) (r := r)) := by
  intro z w he
  exact Subtype.ext (determined z.property w.property
    (congrArg Prod.fst he) (congrArg Prod.snd he))

theorem series_le {β : ℝ} (hβ : 0 ≤ β) :
    series q r β ≤ (r:ℝ) * mass q r β := by
  let g := fun p : Fin r × Profile q r => returnMass r β (number p.2)
  have h : ∑ p, g p = (r:ℝ) * mass q r β := by
    rw [Fintype.sum_prod_type]
    simp only [g,mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← h,series]
  apply sum_le_sum_of_injOn encode (encode_inj.injOn) (subset_univ _)
  · intro i _
    change β ^ count i.val ≤ returnMass r β (count i.val)
    rw [returnMass,ite_eq_left (divisible i.property)]
  · exact fun _ _ _ => returnMass_nn hβ _ _

end Tight.Ptr

-- PART: PSeries
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Ptr

variable {q r : ℕ}
def term (q : ℕ) (β : ℝ) (k : ℕ) := (q.choose k : ℝ) * β^k
def hits (q r : ℕ) (β : ℝ) :=
  ∑ k ∈ range (q+1) with r ∣ k, term q β k

theorem term_nn {β : ℝ} (hb : 0 ≤ β) (q k : ℕ) : 0 ≤ term q β k := by
  unfold term; positivity

theorem term_sum (q : ℕ) (β : ℝ) : ∑ k ∈ range (q+1), term q β k = (1+β)^q := by
  rw [add_comm (1 : ℝ) β,add_pow]
  apply sum_congr rfl
  intro i _
  simp only [term,one_pow,mul_one,mul_comm]

theorem subseries (q r : ℕ) (β : ℝ) :
    ∑ s : Finset (Fin q), (β^s.card - returnMass r β s.card) =
      (1+β)^q - hits q r β := by
  have he := sum_powerset_apply_card (x := (univ : Finset (Fin q)))
    (fun n => β^n - returnMass r β n)
  rw [powerset_univ,card_univ,Fintype.card_fin] at he
  rw [he,← term_sum,hits,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [nsmul_eq_mul,mul_sub,term,returnMass]
  split <;> simp

def sparse [NeZero r] (s : Finset (Fin q)) : Profile q r :=
  fun j => if j ∈ s then ⟨1,Nat.succ_lt_succ (NeZero.pos r)⟩ else 0

theorem sparse_inj [NeZero r] : Injective (sparse (q := q) (r := r)) := by
  intro s t h
  ext j
  have he := congrArg Fin.val (congrFun h j)
  unfold sparse at he
  split_ifs at he <;> simp_all

theorem sparse_number [NeZero r] (s : Finset (Fin q)) :
    number (sparse (r := r) s) = s.card := by
  unfold number sparse
  simp only [apply_ite Fin.val,Fin.val_zero]
  rw [← sum_filter]
  simp

theorem miss [NeZero r] {β : ℝ} (hb : 0 ≤ β) :
    (1+β)^q - hits q r β ≤
      (∑ k : Profile q r, β^number k) - mass q r β := by
  rw [← subseries,mass,← sum_sub_distrib]
  apply sum_le_sum_of_injOn sparse sparse_inj.injOn (subset_univ _)
  · intro i _; rw [sparse_number]
  · intro i _ _
    unfold returnMass
    split
    · exact le_of_eq (sub_self _).symm
    · rw [sub_zero]; positivity

theorem full_sum {β : ℝ} (hb : 0 ≤ β) (hl : β < 1) :
    ∑ k : Profile q r, β^number k ≤ (1/(1-β))^q := by
  have h₁ : (∑ a : Fin (r+1), β^a.val) ≤ 1/(1-β) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => β^i),le_div_iff₀ (by linarith)]
    have h := geom_sum_mul β (r+1)
    linarith [pow_nonneg hb (r+1)]
  have h₂ := Fintype.prod_sum (fun _ : Fin q => fun a : Fin (r+1) => β ^ a.val)
  simp only [prod_pow_eq_pow_sum,prod_const,card_univ,Fintype.card_fin] at h₂
  unfold number
  rw [← h₂]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) h₁ _

theorem majorant [NeZero r] [NeZero q] {β : ℝ} (hb : 0 ≤ β) (hl : β < 1) :
    series q r β ≤ (r:ℝ) * hits q r β +
      r * ((1/(1-β))^q - (1+β)^q) := by
  apply (series_le hb).trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [miss (q := q) (r := r) hb, full_sum (q := q) (r := r) hb hl]

end Tight.Ptr

-- PART: PTail
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Ptr

variable {q r k R : ℕ} {β : ℝ}

theorem step_eq (β : ℝ) (hk : k ≤ q) :
    term q β (k+1) * ((k:ℝ)+1) = term q β k * (((q:ℝ)-k)*β) := by
  have he : ((q.choose (k+1) : ℕ):ℝ)*((k:ℝ)+1) =
      (q.choose k : ℝ)*((q:ℝ)-k) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk]
      using congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq q k)
  unfold term
  rw [pow_succ]
  linear_combination β^k*β*he

theorem rise (hb : 0 ≤ β) (hk : k ≤ q)
    (h : (k:ℝ)+1 ≤ ((q:ℝ)-k)*β) : term q β k ≤ term q β (k+1) := by
  apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)+1 by positivity)
  rw [step_eq β hk]
  exact mul_le_mul_of_nonneg_left h (term_nn hb _ _)

theorem fall (hb : 0 ≤ β) (hk : k ≤ q)
    (h : ((q:ℝ)-k)*β ≤ (k:ℝ)+1) : term q β (k+1) ≤ term q β k := by
  apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)+1 by positivity)
  rw [step_eq β hk]
  exact mul_le_mul_of_nonneg_left h (term_nn hb _ _)

theorem falling {a b : ℕ} (hab : a ≤ b) (hb : b ≤ q)
    (h : ∀ k, a ≤ k → k < q → term q β (k+1) ≤ term q β k) :
    term q β b ≤ term q β a := by
  induction b,hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (h k hk hb).trans (ih (by omega))

theorem spacing {k l : ℕ} (ha : r ∣ k) (hb : r ∣ l) (h : k < l) : k+r ≤ l := by
  have hu := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hb ha)
  omega

theorem tail_sum (hb : 0 ≤ β) (hR : r ∣ R)
    (h : ∀ k, R ≤ k → k < q → term q β (k+1) ≤ term q β k) :
    (r:ℝ) * (∑ k ∈ Ico (R+1) (q+1) with r ∣ k, term q β k) ≤
      ∑ k ∈ Ico (R+1) (q+1), term q β k := by
  let S := (Ico (R+1) (q+1)).filter fun k => r ∣ k
  let D := S ×ˢ range r
  let e := fun p : ℕ × ℕ => p.1 - p.2
  have hd (p : ℕ × ℕ) (hp : p ∈ D) : r ∣ p.1 ∧ R+r ≤ p.1 ∧ p.1 ≤ q ∧ p.2 < r := by
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    obtain ⟨he,hf⟩ := mem_Ico.mp hc
    exact ⟨hd,spacing hR hd he,Nat.le_of_lt_succ hf,mem_range.mp hb⟩
  have hej : Set.InjOn e ↑D := by
    intro i hi j hj he
    have hu := hd i hi
    have hv := hd j hj
    unfold e at he
    rcases lt_trichotomy i.1 j.1 with hlt|heq|hgt
    · have := spacing hu.1 hv.1 hlt; omega
    · exact Prod.ext heq (by omega)
    · have := spacing hv.1 hu.1 hgt; omega
  have hm : D.image e ⊆ Ico (R+1) (q+1) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hu := hd i hi
    unfold e
    exact mem_Ico.mpr (by omega)
  have he : (∑ p ∈ D, term q β p.1) = (r:ℝ) * ∑ k ∈ S, term q β k := by
    unfold D
    rw [sum_product,mul_sum]
    simp only [sum_const,card_range,nsmul_eq_mul]
  change (r:ℝ) * (∑ k ∈ S, term q β k) ≤ _
  rw [← he]
  apply sum_le_sum_of_injOn e hej hm
  · intro i hi
    have hu := hd i hi
    apply falling (Nat.sub_le _ _) hu.2.2.1
    intro k hk
    exact h k (by omega)
  · exact fun _ _ _ => term_nn hb _ _

theorem end_gap {η : ℝ} (hb : 0 ≤ β) (hR : r ∣ R) (hq : R ≤ q)
    (h : ∀ k, R ≤ k → k < q → term q β (k+1) ≤ term q β k)
    (hs : (r:ℝ) * (∑ k ∈ range (R+1) with r ∣ k, term q β k) + η ≤
      ∑ k ∈ range (R+1), term q β k) :
    (r:ℝ) * hits q r β + η ≤ (1+β)^q := by
  have hh : R+1 ≤ q+1 := by omega
  have hm := tail_sum hb hR h
  rw [← term_sum,← sum_range_add_sum_Ico _ hh,hits,sum_filter,
    ← sum_range_add_sum_Ico _ hh]
  rw [sum_filter] at hm hs
  linarith

end Tight.Ptr

-- PART: PShape
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Ptr

variable {q r k : ℕ} {β : ℝ}

structure Shape (q r : ℕ) (β : ℝ) : Prop where
  hr : 4 ≤ r
  hq : r ≤ q
  low : 0 ≤ β
  high : β ≤ 1
  balance : ((q:ℝ)*2-r)*β = r

theorem Shape.up (h : Shape q r β) (hk : 2*(k+1) ≤ r) :
    term q β k ≤ term q β (k+1) := by
  have hq := h.hq
  apply rise h.low (by omega)
  have ht : (2:ℝ)*((k:ℝ)+1) ≤ r := by exact_mod_cast hk
  have ht' : (2:ℝ)*k ≤ r := by linarith
  linarith [h.balance,mul_le_mul_of_nonneg_right ht' h.low]

theorem Shape.down (h : Shape q r β) (hk : r < 2*(k+1)) (hl : k < q) :
    term q β (k+1) ≤ term q β k := by
  apply fall h.low hl.le
  have hk' : (r:ℝ) ≤ 2*k+1 := by exact_mod_cast (show r ≤ 2*k+1 by omega)
  linarith [h.balance,h.high,mul_le_mul_of_nonneg_right hk' h.low]

theorem Shape.first (h : Shape q r β) (hk : 0 < k) (hl : 2*k ≤ r) :
    (r:ℝ)/2 ≤ term q β k := by
  induction k,hk using Nat.le_induction with
  | base =>
    have hu : term q β 1 = (q:ℝ)*β := by simp [term]
    rw [hu]
    linarith [h.balance,mul_nonneg (Nat.cast_nonneg r) h.low]
  | succ k _ ih => exact (ih (by omega)).trans (h.up hl)

theorem Shape.last (h : Shape q r β) (hk : k+1 = r) :
    2 * term q β r ≤ term q β k := by
  have hq := h.hq
  have he := step_eq β (show k ≤ q by omega)
  rw [hk] at he
  have hk' : (2:ℝ)*k ≥ r := by
    have := h.hr
    exact_mod_cast (show 2*k ≥ r by omega)
  have hc : (k:ℝ)+1 = r := by exact_mod_cast hk
  rw [hc] at he
  have hb : 2 * (((q:ℝ)-k)*β) ≤ r := by
    linarith [h.balance,mul_le_mul_of_nonneg_right hk' h.low]
  have hr : (0:ℝ) < r := by exact_mod_cast (show 0 < r from hk ▸ Nat.succ_pos k)
  apply le_of_mul_le_mul_right _ hr
  linarith [mul_le_mul_of_nonneg_left hb (term_nn h.low q k)]

theorem Shape.penult (h : Shape q r β) (hk : k+2 = r) :
    3 * term q β r ≤ term q β k := by
  have hq := h.hq
  have hr := h.hr
  have ht : (2:ℝ)*k ≥ r := by exact_mod_cast (show 2*k ≥ r by omega)
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hk' : (k:ℝ)+2 = r := by exact_mod_cast hk
  have hb : 3 * (((q:ℝ)-k)*β) ≤ 2*((k:ℝ)+1) := by
    linarith [h.balance,mul_le_mul_of_nonneg_right ht h.low]
  have ha := step_eq β (show k ≤ q by omega)
  have hu : 3 * term q β (k+1) ≤ 2 * term q β k := by
    apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)+1 by positivity)
    linarith [mul_le_mul_of_nonneg_left hb (term_nn h.low q k)]
  linarith [h.last (show k+1+1 = r from hk)]

theorem Shape.back (h : Shape q r β) (hk : k < r) (hl : r ≤ 2*k) :
    2 * term q β r ≤ term q β k := by
  have hr := h.hr
  have ht := h.last (show r-1+1 = r by omega)
  apply ht.trans
  apply falling (by omega) (Nat.le_trans (Nat.sub_le _ _) h.hq)
  exact fun i hi => h.down (by omega)

theorem Shape.pair (h : Shape q r β) (hk : 0 < k) (hl : k < r) :
    (r:ℝ)/2 + 2*term q β r ≤ term q β k + term q β (r-k) := by
  by_cases hu : 2*k ≤ r
  · exact add_le_add (h.first hk hu) (h.back (by omega) (by omega))
  · rw [add_comm (term q β k)]
    exact add_le_add (h.first (by omega) (by omega)) (h.back hl (by omega))

theorem Shape.gain (h : Shape q r β) (hk : 0 < k) (hl : k < r) :
    2 + 2*term q β r + (if k = (if r = 4 then 2 else 1) then 1/2 else 0) ≤
      term q β k + term q β (r-k) := by
  have ha := h.pair hk hl
  have hr := h.hr
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  by_cases hc : k = (if r = 4 then 2 else 1)
  · rw [ite_eq_left hc]
    by_cases h₄ : r = 4
    · rw [ite_eq_left h₄] at hc
      subst k
      have hb := h.penult (show 2+2 = r by omega)
      have hf := h.first (show 0 < 2 by omega) (show 2*2 ≤ r by omega)
      rw [show r-2 = 2 by omega]
      linarith
    · have h₅ : (5:ℝ) ≤ r := by exact_mod_cast (show 5 ≤ r by omega)
      linarith
  · rw [ite_eq_right hc]; linarith

end Tight.Ptr

-- PART: PFirst
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Ptr

variable {q r : ℕ} {β : ℝ}

theorem reverse_interval (f : ℕ → ℝ) (r : ℕ) :
    ∑ k ∈ Ico 1 r, f (r-k) = ∑ k ∈ Ico 1 r, f k := by
  apply sum_bij' (fun k _ => r-k) (fun k _ => r-k)
  · intro k hk; rw [mem_Ico] at hk ⊢; omega
  · intro k hk; rw [mem_Ico] at hk ⊢; omega
  · intro k hk; rw [mem_Ico] at hk; omega
  · intro k hk; rw [mem_Ico] at hk; omega
  · exact fun _ _ => rfl

theorem Shape.middle (h : Shape q r β) :
    ((r:ℝ)-1)*(1+term q β r) + 1/4 ≤ ∑ k ∈ Ico 1 r, term q β k := by
  have hr := h.hr
  let i := if r = 4 then 2 else 1
  have hi : i ∈ Ico 1 r := by unfold i; rw [mem_Ico]; split <;> omega
  have hu : (∑ k ∈ Ico 1 r, (2 + 2*term q β r + (if k = i then 1/2 else 0))) ≤
      ∑ k ∈ Ico 1 r, (term q β k + term q β (r-k)) :=
    sum_le_sum fun k hk => h.gain (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
  rw [sum_add_distrib,sum_const,Nat.card_Ico,
    nsmul_eq_mul,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one,
    sum_ite_eq',ite_eq_left hi,sum_add_distrib,reverse_interval] at hu
  linarith

theorem Shape.gap (h : Shape q r β) :
    (r:ℝ) * hits q r β + 1/4 ≤ (1+β)^q := by
  have hr := h.hr
  apply end_gap h.low (dvd_refl r) h.hq
  · intro k hk hq
    exact h.down (by omega) hq
  have hd : (range (r+1)).filter (fun k => r ∣ k) = {0,r} := by
    ext k
    simp only [mem_filter,mem_range,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hk,hm⟩
      by_cases hz : k = 0
      · exact Or.inl hz
      · have := Nat.le_of_dvd (show 0 < k by omega) hm
        exact Or.inr (by omega)
    · rintro (rfl|rfl) <;> simp
  rw [hd,sum_insert (by simp;omega : (0:ℕ) ∉ ({r} : Finset ℕ)),sum_singleton,
    sum_range_succ,← sum_range_add_sum_Ico _ (show 1 ≤ r by omega),sum_range_one]
  have hz : term q β 0 = 1 := by simp [term]
  rw [hz]
  linarith [h.middle]

end Tight.Ptr

-- PART: PThree
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Ptr

variable {q : ℕ} {β : ℝ}

theorem three_gap (hq : 6 ≤ q) (hb : 0 ≤ β) (hs : β ≤ 1/10000)
    (hlo : 2 ≤ (q:ℝ)*β) (hhi : (q:ℝ)*β ≤ 2001/1000) :
    (3:ℝ) * hits q 3 β + 1/20 ≤ (1+β)^q := by
  have hf (k : ℕ) (hk : k ≤ 5) :
      1999/1000 * term q β k ≤ term q β (k+1) * ((k:ℝ)+1) ∧
      term q β (k+1) * ((k:ℝ)+1) ≤ 2001/1000 * term q β k := by
    rw [step_eq β (by omega : k ≤ q),mul_comm (1999/1000 : ℝ),mul_comm (2001/1000 : ℝ)]
    have ht : (k:ℝ) ≤ 5 := by exact_mod_cast hk
    constructor <;> apply mul_le_mul_of_nonneg_left _ (term_nn hb _ _) <;>
      linarith [mul_le_mul_of_nonneg_right ht hb,mul_nonneg (Nat.cast_nonneg k) hb]
  have h : (3:ℝ) * (∑ k ∈ range 7 with 3 ∣ k, term q β k) + 1/20 ≤
      ∑ k ∈ range 7, term q β k := by
    have h₀ := hf 0 (by omega)
    have h₁ := hf 1 (by omega)
    have h₂ := hf 2 (by omega)
    have h₃ := hf 3 (by omega)
    have h₄ := hf 4 (by omega)
    have h₅ := hf 5 (by omega)
    have he : term q β 0 = 1 := by simp [term]
    rw [sum_filter]
    norm_num [sum_range_succ,he] at h₀ h₁ h₂ h₃ h₄ h₅ ⊢
    linarith only [h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.2]
  have hdown (k : ℕ) (hk : 6 ≤ k) (h' : k < q) : term q β (k+1) ≤ term q β k := by
    apply fall hb h'.le
    have ht : (6:ℝ) ≤ k := by exact_mod_cast hk
    linarith [mul_nonneg (Nat.cast_nonneg k) hb]
  have hm := end_gap (r := 3) (R := 6) (η := 1/20) hb (by decide) hq hdown
    (by norm_num; exact h)
  norm_num at hm
  exact hm

theorem regular_choice {r : ℕ} (hr : 4 ≤ r) (hq : 2*r ≤ q) :
    2 ≤ 2*q-r+1 ∧ Shape q r (ratio (2*q-r+1) r) ∧
    (q:ℝ)*ratio (2*q-r+1) r ≤ r := by
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hq' : 2*(r:ℝ) ≤ q := by exact_mod_cast hq
  have he : ratio (2*q-r+1) r = r / ((q:ℝ)*2-r) := by
    unfold ratio
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : r ≤ 2*q)]
    push_cast; ring
  have hd : 0 < (q:ℝ)*2-r := by linarith
  have hlo : 0 ≤ ratio (2*q-r+1) r := by rw [he]; positivity
  have hhi : ratio (2*q-r+1) r ≤ 1 := by
    rw [he,div_le_iff₀ hd]; linarith
  have hu : ((q:ℝ)*2-r) * ratio (2*q-r+1) r = r := by
    rw [he,mul_div_cancel₀ _ hd.ne']
  exact ⟨by omega,⟨hr,by omega,hlo,hhi,hu⟩,
    (mul_le_mul_of_nonneg_right (by linarith : (q:ℝ) ≤ q*2-r) hlo).trans_eq hu⟩

theorem three_choice (hq : 30000 ≤ q) :
    2 ≤ q+q/2+1 ∧
    0 ≤ ratio (q+q/2+1) 3 ∧ ratio (q+q/2+1) 3 ≤ 1/10000 ∧
    2 ≤ (q:ℝ)*ratio (q+q/2+1) 3 ∧
    (q:ℝ)*ratio (q+q/2+1) 3 ≤ 2001/1000 := by
  let m := q+q/2
  have ha : 30000 ≤ (m:ℝ) := by exact_mod_cast (show 30000 ≤ m by unfold m; omega)
  have hb : 2*(m:ℝ) ≤ 3*q := by exact_mod_cast (show 2*m ≤ 3*q by unfold m; omega)
  have hc : 3*(q:ℝ) ≤ 2*m + 1 := by exact_mod_cast (show 3*q ≤ 2*m+1 by unfold m; omega)
  have hd : 0 < (m:ℝ) := by linarith
  have he : ratio (q+q/2+1) 3 = 3/(m:ℝ) := by
    change ratio (m+1) 3 = _
    unfold ratio
    push_cast
    ring
  rw [he,← mul_div_assoc]
  exact ⟨by omega,by positivity,(div_le_iff₀ hd).mpr (by linarith),
    (le_div_iff₀ hd).mpr (by linarith),(div_le_iff₀ hd).mpr (by linarith)⟩

end Tight.Ptr

-- PART: PError
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Ptr

variable {q r : ℕ} {β : ℝ}

def loss (r : ℕ) := 1/(40*Real.exp (r:ℝ))
def threshold (r : ℕ) := 40*Real.exp (2*r)*(r:ℝ)^3

theorem loss_pos (r : ℕ) : 0 < loss r := by unfold loss; positivity
theorem loss_lt (r : ℕ) : loss r < 1 := by
  unfold loss
  rw [div_lt_iff₀ (by positivity)]
  linarith [Real.add_one_le_exp (r:ℝ),Nat.cast_nonneg (α := ℝ) r]

theorem approx (hb : 0 ≤ β) (hs : β ≤ 1/2) (hq : 0 < q)
    (hbq : (q:ℝ)*β ≤ r) (ht : threshold r ≤ q) :
    (r:ℝ) * ((1/(1-β))^q - (1+β)^q) ≤ 1/40 := by
  have hb' : 0 < 1-β := by linarith
  have hq' : (0:ℝ) < q := by positivity
  have ha : 1/(1-β) ≤ Real.exp (2*β) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [div_le_iff₀ hb']
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hs)]
  have hv : (1/(1-β))^q ≤ Real.exp (2*r) := by
    apply (pow_le_pow_left₀ (by positivity) ha q).trans
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith
  have hh : 1 - (1-β^2)^q ≤ (q:ℝ)*β^2 := by
    have h := one_add_mul_le_pow (show -2 ≤ -(β^2) by nlinarith) q
    rw [← sub_eq_add_neg] at h
    linarith
  have hx : (1/(1-β))^q * (1-β^2)^q = (1+β)^q := by
    rw [← mul_pow]
    congr 1
    field_simp
    ring
  have hc : (1/(1-β))^q - (1+β)^q ≤ Real.exp (2*r) * ((q:ℝ)*β^2) := by
    rw [← hx,← mul_one_sub]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans
      (mul_le_mul_of_nonneg_right hv (by positivity))
  apply (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg r)).trans
  have ht' : 40*Real.exp (2*r)*(r:ℝ)^3 ≤ q := ht
  have hu := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg q) hb) hbq 2
  have h₁ := mul_le_mul_of_nonneg_left hu
    (show (0:ℝ) ≤ 40*Real.exp (2*r)*r by positivity)
  apply le_of_mul_le_mul_right _ hq'
  linarith

theorem denominator (hr : 0 < r) (hb : 0 ≤ β) (hbq : (q:ℝ)*β ≤ r) :
    (1+β)^q ≤ (1+β/r)^(q*r) ∧ (1+β/r)^(q*r) ≤ Real.exp r := by
  have hr' : (0:ℝ) < r := by positivity
  have h := one_add_mul_le_pow (show -2 ≤ β/(r:ℝ) by
    linarith [div_nonneg hb hr'.le]) r
  rw [mul_div_cancel₀ _ hr'.ne'] at h
  constructor
  · rw [Nat.mul_comm q r,pow_mul]
    exact pow_le_pow_left₀ (by positivity) h _
  · have ht : 1+β/r ≤ Real.exp (β/r) := by
      rw [add_comm]; exact Real.add_one_le_exp _
    apply (pow_le_pow_left₀ (by positivity) ht _).trans
    rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ hr'.ne']
    exact hbq

theorem reduction [NeZero r] [NeZero q] (hb : 0 ≤ β) (hs : β ≤ 1/2)
    (hbq : (q:ℝ)*β ≤ r) (ht : threshold r ≤ q)
    (hg : (r:ℝ)*hits q r β + 1/20 ≤ (1+β)^q) :
    series q r β ≤ (1-loss r) * (1+β/r)^(q*r) := by
  have h₁ := majorant (q := q) (r := r) hb (by linarith)
  have h₂ := approx hb hs (NeZero.pos q) hbq ht
  obtain ⟨ha,hb'⟩ := denominator (NeZero.pos r) hb hbq
  have h₃ : loss r * (1+β/r)^(q*r) ≤ 1/40 := by
    apply (mul_le_mul_of_nonneg_left hb' (loss_pos r).le).trans_eq
    unfold loss
    field_simp
  linarith

theorem choose_M [NeZero r] [NeZero q] (hr : 3 ≤ r) (hq : 30000 ≤ q)
    (hl : 2*r ≤ q) (ht : threshold r ≤ q) :
    ∃ M : ℕ, 2 ≤ M ∧ 0 ≤ ratio M r ∧
      series q r (ratio M r) ≤ (1-loss r) * (1+ratio M r/r)^(q*r) := by
  rcases hr.eq_or_lt with he|he
  · subst r
    obtain ⟨hm,hb,hs,hlo,hhi⟩ := three_choice hq
    refine ⟨_,hm,hb,reduction hb (by linarith) ?_ ht ?_⟩
    · norm_num; linarith
    · norm_num; exact three_gap (by omega) hb hs hlo hhi
  · obtain ⟨hm,h,hbq⟩ := regular_choice he hl
    refine ⟨_,hm,h.low,reduction h.low ?_ hbq ht (by linarith [h.gap])⟩
    have hl' : 2*(r:ℝ) ≤ q := by exact_mod_cast hl
    apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ) by positivity)
    linarith

end Tight.Ptr

-- PART: PMean
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Ptr

variable {r q M : ℕ} {X : Type} [Fintype X] [Nonempty X]

theorem jensen {s : ℝ} (hs : 1 ≤ s) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    av f ^ s ≤ av (fun x => f x ^ s) := by
  have hc := Fintype.card_pos (α := X)
  have h : (∑ _ : X, (Fintype.card X : ℝ)⁻¹) = 1 := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  simpa only [av,← mul_sum,div_eq_inv_mul] using
    Real.rpow_arith_mean_le_arith_mean_rpow univ _ f (fun _ _ => by positivity) h
      (fun x _ => hf x) hs

variable [NeZero r]

theorem base_pos : 0 < base r := by
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  unfold base; positivity

theorem base_le : base r ≤ 1 := by
  have hr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast (NeZero.pos r : 1 ≤ r)
  exact pow_le_one₀ (by positivity) ((div_le_iff₀ hr).mpr (by linarith))

variable [NeZero M]

theorem mean_edge :
    base r ≤ av (fun s : Outcome X M r => vol (edge r (game s))) +
      (r:ℝ)^2 / Fintype.card X := by
  have h₁ : base r ≤ av (fun s : Outcome X M r => vol (edge r (game s))) +
      vol (fun z : Tuple r X => ¬ Injective z) := by
    unfold vol
    rw [av_comm,← av_add]
    apply av_lower
    intro z
    by_cases hz : Injective z
    · have he : (fun s : Outcome X M r => ind (edge r (game s) z)) =
          (fun s : Outcome X M r => ind (game s (univ.image z))) := by
        funext s; simp only [edge,hz,true_and]
      rw [he,ind_no (not_not.mpr hz),add_zero]
      exact (marginal (M := M) (r := r) (S := univ.image z) (by rw [card_image_of_injective _ hz,card_univ,Fintype.card_fin])).ge
    · rw [ind_yes hz]
      have h := av_nn (fun s : Outcome X M r => ind_nn (edge r (game s) z))
      linarith [base_le (r := r)]
  apply h₁.trans
  apply add_le_add_right
  simpa only [Fintype.card_fin] using (collision (V := Fin r) (X := X))

theorem mean_hom (hr : 3 ≤ r) (hq : 2 ≤ q) (hm : 2 ≤ M)
    (hb : 0 ≤ ratio M r) (hs : series q r (ratio M r) ≤ (1-loss r) * (1+ratio M r/r)^(q*r)) :
    av (fun s : Outcome X M r => homDensity r q (game s)) ≤
    (1-loss r) * (base r)^(q*r) +
      ((q*r : ℕ):ℝ)^2 / Fintype.card X := by
  have hsub (s : Outcome X M r) :
      homDensity r q (game s) =
      vol (fun f : Pos q r → X => IsHom (game s) (grouped q r X f)) :=
    (vol_equiv (grouped q r X) (fun z => IsHom (game s) z)).symm
  have h (f : Pos q r → X) :
      vol (fun s : Outcome X M r => IsHom (game s) (grouped q r X f)) ≤
      (1-loss r) * (base r)^(q*r) + ind (¬ Injective f) := by
    by_cases hf : Injective f
    · rw [ind_no (not_not.mpr hf),add_zero]
      apply (vol_eq fun s : Outcome X M r => hom_place (game s) hf).trans_le
      apply (injective_upper hr hq hm hf).trans
      have hr' : (0 : ℝ) < r := by positivity
      have hd : 0 < 1+ratio M r/r := by positivity
      apply (mul_le_mul_of_nonneg_left hs (by unfold base; positivity)).trans_eq
      rw [div_pow,mul_comm (1-loss r),← mul_assoc,div_mul_cancel₀ _ (by positivity)]
      exact mul_comm _ _
    · rw [ind_yes hf]
      exact (vol_le _).trans (le_add_of_nonneg_left
        (mul_nonneg (sub_nonneg.mpr (loss_lt r).le) (by unfold base; positivity)))
  have h₁ := av_le h
  rw [av_add,av_const] at h₁
  have h₂ : vol (fun f : Pos q r → X => ¬ Injective f) ≤
      ((q*r : ℕ):ℝ)^2 / Fintype.card X := by
    simpa only [Pos,Fintype.card_prod,Fintype.card_fin] using
      (collision (V := Pos q r) (X := X))
  simp_rw [hsub]
  unfold vol
  rw [av_comm]
  exact h₁.trans (add_le_add_right h₂ _)

end Tight.Ptr

-- PART: PFinite
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Ptr

variable {q r : ℕ}

def surplus (r : ℕ) := Real.log (1-loss r/2) / Real.log (base r/2)

theorem surplus_pos [NeZero r] : 0 < surplus r := by
  have h₁ := loss_pos r
  have h₂ := loss_lt r
  have h₃ := base_pos (r := r)
  have h₄ := base_le (r := r)
  exact div_pos_of_neg_of_neg (Real.log_neg (by linarith) (by linarith))
    (Real.log_neg (by linarith) (by linarith))

theorem surplus_eq [NeZero r] :
    (base r / 2) ^ surplus r = 1 - loss r / 2 := by
  have h := base_pos (r := r)
  have h₁ := base_le (r := r)
  have h₂ := loss_lt r
  have hp : 0 < base r/2 := by positivity
  have hn := Real.log_neg hp (by linarith)
  rw [Real.rpow_def_of_pos hp,mul_comm,surplus,div_mul_cancel₀ _ hn.ne,
    Real.exp_log (by linarith)]

theorem choose_size (n r : ℕ) [NeZero r] :
    ∃ m : ℕ, 0 < m ∧ (r:ℝ)^2 / m ≤ base r / 2 ∧
      ((n:ℝ)^2 + n*r^2)/m < (base r)^n * (loss r/2) := by
  let p := (base r)^n * (loss r/2)
  have hp₀ := base_pos (r := r)
  have hd := loss_pos r
  have hp : 0 < p := by unfold p; positivity
  let t := (n:ℝ)^2 + n*r^2
  have ht : 0 ≤ t := by unfold t; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (max ((r:ℝ)^2/(base r/2)) (t/p))
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hm
  have hm' : (0:ℝ) < m := (div_nonneg ht hp.le).trans_lt hb
  refine ⟨m,by exact_mod_cast hm',?_,?_⟩
  · rw [div_le_iff₀ hm',mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp ha).le
  · rw [div_lt_iff₀ hm',mul_comm ((base r)^n * (loss r/2))]
    exact (div_lt_iff₀ hp).mp hb

theorem separate_means [NeZero r] {n m : ℕ} {p t : ℝ}
    (h₁ : (r:ℝ)^2 / m ≤ base r / 2)
    (h₂ : ((n:ℝ)^2 + n*r^2)/m < (base r)^n * (loss r/2))
    (hp : 0 ≤ p) (hpu : p ≤ 1) (hpl : base r ≤ p + (r:ℝ)^2/m)
    (ht : t ≤ (1-loss r) * (base r)^n + (n:ℝ)^2/m) :
    t < p^((n:ℝ)+surplus r) := by
  have hl : base r/2 ≤ p := by linarith
  have h₀ := base_pos (r := r)
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hl
  have h := slope n h₀.le hp base_le hpu (by positivity) hpl
  have hc := Real.rpow_le_rpow (by positivity) hl (surplus_pos (r := r)).le
  rw [surplus_eq] at hc
  rw [Real.rpow_add hp',Real.rpow_natCast]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hc (pow_nonneg hp _))
  have hd := loss_pos r
  have hv := loss_lt r
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 1-loss r/2 by linarith)
  have hw := mul_nonneg (show 0 ≤ n*((r:ℝ)^2/m) by positivity) hd.le
  rw [add_div,mul_div_assoc] at h₂
  linarith

theorem tuned_host [NeZero r] [NeZero q] (hr : 3 ≤ r) (hq : 30000 ≤ q)
    (hl : 2*r ≤ q) (ht : threshold r ≤ q)
    {X : Type} [Fintype X] [Nonempty X]
    (h₁ : (r:ℝ)^2 / Fintype.card X ≤ base r / 2)
    (h₂ : (((q*r:ℕ):ℝ)^2 + ((q*r:ℕ):ℝ)*r^2)/Fintype.card X <
      (base r)^(q*r) * (loss r/2)) :
    ∃ H : Finset X → Prop, 0 < homDensity r q H ∧
      homDensity r q H < vol (edge r H) ^ ((r:ℝ)*q+surplus r) := by
  obtain ⟨M,hM,hb,hs⟩ := choose_M hr hq hl ht
  let _ : NeZero M := ⟨by omega⟩
  let p := fun w : Outcome X M r => vol (edge r (game w))
  let t := fun w : Outcome X M r => homDensity r q (game w)
  have hp (w) : 0 ≤ p w := vol_nn _
  have hpl : base r ≤ av p + (r:ℝ)^2/Fintype.card X :=
    mean_edge (X := X) (M := M) (r := r)
  have htu : av t ≤ (1-loss r) * (base r)^(q*r) + ((q*r:ℕ):ℝ)^2/Fintype.card X :=
    mean_hom (X := X) hr (by omega : 2 ≤ q) hM hb hs
  have hu := separate_means h₁ h₂ (av_nn hp) (show av p ≤ 1 from av_upper fun _ => vol_le _) hpl htu
  rw [Nat.cast_mul,mul_comm (q:ℝ)] at hu
  have hd : (1:ℝ) ≤ r*q+surplus r := by
    have h₃ : (1:ℝ) ≤ r*q := by
      exact_mod_cast (show 1 ≤ r*q from Nat.mul_pos (NeZero.pos r) (NeZero.pos q))
    linarith [surplus_pos (r := r)]
  have he : ∃ w, t w < (p w)^((r:ℝ)*q+surplus r) := by
    by_contra! hf
    exact hu.not_ge ((jensen hd p hp).trans (av_le hf))
  obtain ⟨w,hw⟩ := he
  refine ⟨game w,positive_cycle _ _ ?_,hw⟩
  rcases (hp w).eq_or_lt with hz|hz
  · rw [← hz,Real.zero_rpow (by linarith : (r:ℝ)*q+surplus r ≠ 0)] at hw
    exact (hw.not_ge (show 0 ≤ t w from vol_nn _)).elim
  · exact hz

theorem finite_host [NeZero r] [NeZero q] (hr : 3 ≤ r) (hq : 30000 ≤ q)
    (hl : 2*r ≤ q) (ht : threshold r ≤ q) :
    ∃ m : ℕ, 0 < m ∧ ∃ H : Finset (Fin m) → Prop, 0 < homDensity r q H ∧
      homDensity r q H < vol (edge r H) ^ ((r:ℝ)*q+surplus r) := by
  obtain ⟨m,hm,h₁,h₂⟩ := choose_size (q*r) r
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  refine ⟨m,hm,tuned_host hr hq hl ht ?_ ?_⟩
  · rw [Fintype.card_fin]; exact h₁
  · rw [Fintype.card_fin]; exact h₂

end Tight.Ptr

-- PART: PFinish
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Ptr

variable {q r : ℕ}

theorem lower_long (hr : 3 ≤ r) (hq : 30000 ≤ q)
    (hl : 2*r ≤ q) (hw : threshold r ≤ q) :
    (r:ℝ)*q + surplus r < sidExp r q := by
  let _ : NeZero q := ⟨by omega⟩
  let _ : NeZero r := ⟨by omega⟩
  obtain ⟨m,hm,H,ht,he⟩ := finite_host hr hq hl hw
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hd : (0:ℝ) < r*q + surplus r := by
    have := surplus_pos (r := r)
    positivity
  have hp : 0 < vol (edge r H) := by
    rcases (vol_nn (edge r H)).eq_or_lt with h|h
    · rw [← h,Real.zero_rpow hd.ne'] at he
      exact (he.not_ge ht.le).elim
    · exact h
  let s := Real.log (homDensity r q H) / Real.log (vol (edge r H))
  have hneg := Real.log_neg hp (edge_lt_one H (by omega))
  have hs : (r:ℝ)*q + surplus r < s := by
    apply (lt_div_iff_of_neg hneg).mpr
    have hh := Real.log_lt_log ht he
    rwa [Real.log_rpow hp] at hh
  have ha : Attained r q s := by
    refine ⟨hd.le.trans hs.le,Fin m,inferInstance,inferInstance,H,ht,?_⟩
    rw [Real.rpow_def_of_pos hp,mul_comm]
    unfold s
    rw [div_mul_cancel₀ _ hneg.ne,Real.exp_log ht]
  exact hs.trans_le (le_csSup (exponent_bounded (by omega) (by omega))
    (show s ∈ {u : ℝ | Attained r q u} from ha))

theorem finitely_many (hr : 3 ≤ r) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 2 ≤ q → q < L → (r:ℝ)*q + c < sidExp r q := by
  induction L with
  | zero => exact ⟨1,one_pos,fun q _ h => (Nat.not_lt_zero q h).elim⟩
  | succ L ih =>
    obtain ⟨c,hc,h⟩ := ih
    by_cases hl : 2 ≤ L
    · have hs := strict_sidExp hr hl
      let d := (sidExp r L - (r:ℝ)*L)/2
      have hd : 0 < d := by unfold d; linarith
      refine ⟨min c d,lt_min hc hd,?_⟩
      intro q hq hq'
      rcases (Nat.lt_succ_iff.mp hq').eq_or_lt with he|he
      · subst q
        have hh := min_le_right c d
        unfold d at *
        linarith
      · exact lt_of_le_of_lt (add_le_add_right (min_le_left c d) _) (h _ hq he)
    · exact ⟨1,one_pos,fun q h₁ h₂ => by omega⟩

/-- A positive lower error independent of the length, on true finite hosts. -/
theorem lower_uniform (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 2 ≤ q → (r:ℝ)*q + c < sidExp r q := by
  let _ : NeZero r := ⟨by omega⟩
  obtain ⟨L,hL⟩ := exists_nat_gt (threshold r)
  obtain ⟨c,hc,h⟩ := finitely_many hr (30000+2*r+L)
  refine ⟨min c (surplus r),lt_min hc surplus_pos,?_⟩
  intro q hq
  by_cases hq' : q < 30000+2*r+L
  · exact lt_of_le_of_lt (add_le_add_right (min_le_left ..) _) (h _ hq hq')
  · have hL' : (L:ℝ) ≤ q := by exact_mod_cast (show L ≤ q by omega)
    exact lt_of_le_of_lt (add_le_add_right (min_le_right ..) _)
      (lower_long hr (by omega) (by omega) (hL.le.trans hL'))

end Tight.Ptr

-- PART: PBoth
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Ptr

/-- For every fixed uniformity r ≥ 3 the additive error is Θ_r(1),
uniformly for every partite tight cycle of length at least twice r. -/
theorem sharp_additive {r : ℕ} (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 2 ≤ q →
      (r:ℝ)*q+c < sidExp r q ∧ sidExp r q ≤ (r:ℝ)*q + Turn.extra r := by
  obtain ⟨c,hc,h⟩ := lower_uniform hr
  exact ⟨c,hc,fun q hq => ⟨h q hq,(Turn.bounded_gap hr hq).2⟩⟩

theorem triple_sharp :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 2 ≤ q →
      3*(q:ℝ)+c < sidExp 3 q ∧ sidExp 3 q ≤ 3*(q:ℝ)+251 := by
  have h := sharp_additive (r := 3) le_rfl
  norm_num [Turn.extra] at h
  exact h

#print axioms marginal
#print axioms injective_upper
#print axioms series_le
#print axioms choose_M
#print axioms finite_host
#print axioms lower_long
#print axioms lower_uniform
#print axioms sharp_additive
#print axioms triple_sharp

end Tight.Ptr
