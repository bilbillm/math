import TightCycles

/-!
# Bounded additive error for tight-cycle Sidorenko exponents

AI-assisted research addendum. The only local dependency is the original
TightCycles.lean; its exact digest is checked by the rebuild script.
The last declarations prove a length-independent bound, including
3*q < s(C^(3)_{3*q}) ≤ 3*q+251 for every q ≥ 2.
-/

-- PART: AScore
/-! A scale-sensitive maximal score. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Turn
variable {r : ℕ} {X : Type} [Fintype X] [Nonempty X]

def cost (m η w : ℝ) := m + 8*η*w
def bonus (m η w : ℝ) := m^2 / (2*cost m η w)
def level (m η w : ℝ) := 4*η*m^2 / (cost m η w)^2

theorem cost_pos {m η w : ℝ} (hm : 0 < m) (he : 0 < η) (hw : 0 ≤ w) :
    0 < cost m η w := by unfold cost; positivity

theorem level_pos {m η w : ℝ} (hm : 0 < m) (he : 0 < η) (hw : 0 ≤ w) :
    0 < level m η w := div_pos (by positivity) (pow_pos (cost_pos hm he hw) _)

theorem bonus_profit {m η v w : ℝ} (hm : 0 < m) (he : 0 < η)
    (hv : 0 ≤ v) (hvw : v < w) :
    level m η w * (w-v) < bonus m η v - bonus m η w := by
  have hδ := cost_pos hm he hv
  have hd : cost m η v < cost m η w := by
    unfold cost; exact add_lt_add_right (mul_lt_mul_of_pos_left hvw (by positivity)) _
  have hD := hδ.trans hd
  have heq : cost m η w - cost m η v = 8*η*(w-v) := by unfold cost; ring
  calc
    _ = m^2 * (cost m η w - cost m η v) / (2*cost m η w * cost m η w) := by
      rw [heq]; unfold level; field_simp; ring
    _ < m^2 * (cost m η w - cost m η v) / (2*cost m η v * cost m η w) := by
      exact div_lt_div_of_pos_left (mul_pos (by positivity) (sub_pos.mpr hd))
        (by positivity) (mul_lt_mul_of_pos_right (by linarith) hD)
    _ = _ := by unfold bonus; field_simp

theorem optimal (P : Tuple r X → Prop) {η : ℝ} (hm : 0 < vol P) (he : 0 < η) :
    ∃ Q : Tuple r X → Prop, (∀ x, Q x → P x) ∧ 0 < vol Q ∧
      Core Q (level (vol P) η (width Q)) := by
  let m := vol P
  let S := fun Q : Tuple r X → Prop => vol Q + bonus m η (width Q)
  let U := univ.filter (fun Q : Tuple r X → Prop => ∀ x, Q x → P x)
  have hp : P ∈ U := mem_filter.mpr ⟨mem_univ _,fun _ h => h⟩
  obtain ⟨Q,hq,hmax⟩ := exists_max_image U S ⟨P,hp⟩
  have hqp : ∀ x, Q x → P x := (mem_filter.mp hq).2
  have hmp : 0 < m := hm
  have hqv : 0 < vol Q := by
    have hv : bonus m η (width Q) ≤ m/2 := by
      have hD := cost_pos hmp he (width_nn Q)
      unfold bonus
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      unfold cost
      nlinarith [mul_nonneg (mul_nonneg hmp.le he.le) (width_nn Q)]
    have hW : 0 < bonus m η (width P) :=
      div_pos (by positivity) (mul_pos (by norm_num) (cost_pos hmp he (width_nn P)))
    have h := hmax P hp
    unfold S at h
    change m + _ ≤ _ at h
    linarith
  refine ⟨Q,hqp,hqv,?_⟩
  intro x hx i
  let d := level m η (width Q)
  have hd : 0 < d := level_pos hmp he (width_nn Q)
  change d ≤ _
  by_contra! hsmall
  let L := fun y => occ i Q y ∧ deg i Q y < d
  let T := fun y => Q y ∧ ¬ L y
  have hL : Flat i L := by
    intro y a
    simp only [L,occ_flat Q i y a,deg_upd]
  have hpos : 0 < vol L := vol_pos (x := x) ⟨in_occ hx i,hsmall⟩
  have hT : T ∈ U := mem_filter.mpr ⟨mem_univ _,fun y hy => hqp _ hy.1⟩
  have hcost : vol Q - vol T ≤ d * vol L := by
    refine (vol_diff Q T).trans ?_
    apply le_trans _ (vol_line_upper (P := Q) hL (fun _ h => le_of_lt h.2))
    exact vol_mono (fun y h => ⟨h.1,Classical.byContradiction fun h' => h.2 ⟨h.1,h'⟩⟩)
  have hwidth : vol L ≤ width Q - width T := by
    apply le_trans _ (width_drop (P := Q) (Q := T) (fun _ h => h.1) i)
    rw [le_sub_iff_add_le]
    unfold vol
    rw [← av_add]
    apply av_le
    intro y
    by_cases hy : L y
    · have ht : ¬ occ i T y := fun ⟨a,ha⟩ => ha.2 ((hL _ a).mpr hy)
      rw [ind_yes hy,ind_yes hy.1,ind_no ht,add_zero]
    · rw [ind_no hy,zero_add]
      exact ind_mono fun ⟨a,ha⟩ => ⟨a,ha.1⟩
  have ht := hmax T hT
  unfold S at ht
  have hbonus := bonus_profit hmp he (width_nn T) (sub_pos.mp (hpos.trans_le hwidth))
  change d * _ < _ at hbonus
  linarith [mul_le_mul_of_nonneg_left hwidth hd.le]

end Tight.Turn
end

-- PART: AGrow
/-! The score forces expansion if no target core has been found. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Turn
variable {r : ℕ} {X : Type} [Fintype X] [Nonempty X]

theorem level_bound {m η w : ℝ} (hm : 0 < m) (he : 0 < η) (hw : 0 ≤ w)
    (hs : level m η w < η) : m < 8*η*w := by
  by_contra! h
  have hb : cost m η w ≤ 2*m := by unfold cost; linarith
  have hp := cost_pos hm he hw
  apply hs.not_ge
  unfold level
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hb 2) he.le).trans_eq (by ring)

theorem cost_square {m η w δ v R : ℝ} (hm : 0 < m) (he : 0 < η) (hw : 0 ≤ w)
    (hd : 0 < δ)
    (hs : m < 8*η*w) (hk : δ*w ≤ R*v) (ha : 64*R^2*η ≤ δ) :
    δ*m^2 ≤ level m η w * v^2 := by
  have hD := cost_pos hm he hw
  have h : δ * cost m η w ≤ 16 * η * (R * v) := by
    have hu : cost m η w ≤ 16*η*w := by unfold cost; linarith
    calc
      _ ≤ δ * (16*η*w) := mul_le_mul_of_nonneg_left hu hd.le
      _ = 16 * η * (δ * w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)
  have hsq : δ * (cost m η w)^2 ≤ 4 * η * v^2 := by
    apply le_of_mul_le_mul_left _ hd
    calc
      _ = (δ * cost m η w)^2 := by ring
      _ ≤ (16 * η * (R * v))^2 := pow_le_pow_left₀ (by positivity) h 2
      _ = (64*R^2*η) * (4 * η * v^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (by positivity)
  unfold level
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right hsq (sq_nonneg m) using 1 <;> ring

structure Params (r M : ℕ) where
  a : ℝ
  η : ℝ
  δ : ℝ
  g : ℝ
  ap : 0 < a
  ep : 0 < η
  dp : 0 < δ
  ge : 1 ≤ g
  rate : 8 * (r:ℝ) * η * g ≤ δ
  square : 64 * (r:ℝ)^2 * η ≤ δ
  beyond : 1 < a * g^M
  de : η ≤ δ
  dl : δ ≤ 1

omit [Nonempty X] in
theorem widest (C : Tuple r X → Prop) (hr : 0 < r) :
    ∃ i : Fin r, width C ≤ r * vol (occ i C) := by
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset (Fin r)) (fun i => vol (occ i C))
    ⟨⟨0,hr⟩,mem_univ _⟩
  refine ⟨i,?_⟩
  have h := sum_le_sum (s := univ) (fun j hj => hi j hj)
  simpa only [width,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h

theorem grow {M : ℕ} {A F : Tuple r X → Prop} (c : Params r M)
    (hr : 0 < r) (hA : ∀ x, A x → F x) (hF : Core F c.δ) (hm : 0 < vol A) :
    (∃ B : Tuple r X → Prop, (∀ x, B x → A x) ∧ Core B c.η ∧ 0 < vol B) ∨
    (∃ (B : Tuple r X → Prop) (t : ℝ) (i : Fin r), (∀ x, B x → A x) ∧
      0 < t ∧ t ≤ c.η ∧ Core B t ∧
      c.g * vol A ≤ vol (fun x => F x ∧ occ i B x) ∧
      c.δ * vol A^2 ≤ t * vol (fun x => F x ∧ occ i B x)^2) := by
  obtain ⟨B,hB,hp,hc⟩ := optimal A hm c.ep
  let t := level (vol A) c.η (width B)
  rcases le_or_gt c.η t with hu|hu
  · exact .inl ⟨B,hB,fun x hx i => hu.trans (hc _ hx i),hp⟩
  right
  obtain ⟨i,hi⟩ := widest B hr
  refine ⟨B,t,i,hB,level_pos hm c.ep (width_nn B),hu.le,hc,?_⟩
  let D := fun x => F x ∧ occ i B x
  have hw := width_nn B
  have hk := level_bound hm c.ep hw hu
  have hf : c.δ * vol (occ i B) ≤ vol D := by
    apply vol_line_lower (occ_flat _ _)
    intro x hx
    obtain ⟨a,ha⟩ := hx
    have h := hF _ (hA _ (hB _ ha)) i
    rwa [deg_upd] at h
  have hR : (0:ℝ) < r := by positivity
  have hδ := c.dp
  have he := c.ep
  have hG := zero_lt_one.trans_le c.ge
  have hmv : c.δ * width B ≤ r * vol D := by
    calc
      _ ≤ c.δ * (r * vol (occ i B)) := mul_le_mul_of_nonneg_left hi hδ.le
      _ = r * (c.δ * vol (occ i B)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hf hR.le
  refine ⟨?_,cost_square hm he hw hδ hk hmv c.square⟩
  apply le_of_mul_le_mul_left _ hR
  calc
    _ ≤ (r:ℝ) * (c.g * (8*c.η*width B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk.le hG.le) hR.le
    _ = 8 * (r:ℝ) * c.η * c.g * width B := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right c.rate hw).trans hmv

end Tight.Turn
end

-- PART: AStep
/-! Single-coordinate operators and cyclic phases. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Turn
variable {r : ℕ} {X : Type} [Fintype X] [Nonempty X]


def step (E : Tuple r X → Prop) (i : Fin r) (x y : Tuple r X) : ℝ :=
  ind (E x) * ind (E y) * av (fun a => unitK _ (update x i a) y)

omit [Nonempty X] in
theorem step_nn (E : Tuple r X → Prop) (i : Fin r) (x y : Tuple r X) :
    0 ≤ step E i x y := by
  refine mul_nonneg (mul_nonneg (ind_nn _) (ind_nn _)) (av_nn ?_)
  intro a; unfold unitK; split <;> positivity

omit [Fintype X] [Nonempty X] in
theorem update_test (i : Fin r) (x y : Tuple r X) (a : X) :
    update x i a = y ↔ a = y i ∧ update x i (y i) = y := by
  constructor
  · intro h; subst y; simp
  · rintro ⟨rfl,h⟩; exact h

omit [Nonempty X] in
theorem update_sum (i : Fin r) (x y : Tuple r X) :
    av (fun a => unitK _ (update x i a) y) =
    (if update x i (y i) = y then (Fintype.card (Tuple r X) : ℝ) else 0) /
      Fintype.card X := by
  unfold av
  congr 1
  rw [sum_eq_single (y i)]
  · by_cases h : update x i (y i) = y <;> simp [unitK,h]
  · intro a _ hne
    exact ite_eq_right fun h => hne ((update_test i x y a).mp h).1
  · simp

omit [Nonempty X] in
theorem step_sym (E : Tuple r X → Prop) (i : Fin r) (x y : Tuple r X) :
    step E i x y = step E i y x := by
  have ht : update x i (y i) = y ↔ update y i (x i) = x := by
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [← h]; simp
  unfold step
  rw [update_sum,update_sum,mul_comm (ind (E x))]
  simp only [ht]

theorem act_step (E : Tuple r X → Prop) (i : Fin r)
    (f : Tuple r X → ℝ) (x : Tuple r X) :
    av (fun y => step E i x y * f y) =
      av (fun a => ind (E x) * ind (E (update x i a)) * f (update x i a)) := by
  simp only [step,← mul_av,← av_mul]
  rw [av_comm]
  apply av_eq
  intro a
  let g := fun y : Tuple r X => ind (E x) * ind (E y) * f y
  have h := congrFun (congrFun (unit_conv (X := Tuple r X) (fun y _ => g y))
    (update x i a)) x
  apply Eq.trans _ h
  apply av_eq
  intro y
  unfold g
  ring

variable [NeZero r]

def reg (r : ℕ) [NeZero r] (c : ℕ) : Fin r := ⟨c%r,Nat.mod_lt _ (NeZero.pos r)⟩

def rot (r : ℕ) [NeZero r] (c : ℕ) : Order r :=
  Equiv.ofBijective (fun i : Fin r => reg r (c+i.val)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,rfl⟩
    intro i j hij
    have h : i.val ≡ j.val [MOD r] :=
      Nat.ModEq.add_left_cancel' c (congrArg Fin.val hij)
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt] using h))

theorem rot_eq (c : ℕ) (i : Fin r) : rot r c i = reg r (c+i.val) := rfl

theorem rot_zero {c : ℕ} (hc : r ∣ c) : rot r c = direct r := by
  ext i
  rw [rot_eq]
  change (c+i.val)%r = i.val
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hc,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt i.isLt]

def K (E : Tuple r X → Prop) (c : ℕ) : ℕ → Ker (Tuple r X)
  | 0 => unitK _
  | s+1 => conv (step E (reg r c)) (K E (c+1) s)

omit [Nonempty X] in
theorem K_nn (E : Tuple r X → Prop) (c s : ℕ) (x y : Tuple r X) :
    0 ≤ K E c s x y := by
  induction s generalizing x c with
  | zero => unfold K unitK; split <;> positivity
  | succ s ih => exact av_nn fun z => mul_nonneg (step_nn _ _ _ _) (ih _ _)

theorem K_add (E : Tuple r X → Prop) (c s t : ℕ) :
    K E c (s+t) = conv (K E c s) (K E (c+s) t) := by
  induction s generalizing c with
  | zero => rw [zero_add,K,unit_conv,Nat.add_zero]
  | succ s ih =>
    rw [Nat.succ_add,K,ih,K,conv_assoc,show c+1+s=c+(s+1) by omega]

theorem K_last (E : Tuple r X → Prop) (c s : ℕ) :
    K E c (s+1) = conv (K E c s) (step E (reg r (c+s))) := by
  rw [K_add,K,K,conv_unit]

end Tight.Turn
end

-- PART: AScan
/-! A full scan recovers exactly the window indicator. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Turn
variable {r : ℕ} {X : Type} [Fintype X] [Nonempty X]

def Good (E : Tuple r X → Prop) (σ : Order r) (s : ℕ) (x z : Tuple r X) :=
  ∀ t, t ≤ s → E (cut σ t x z)

omit [Fintype X] [Nonempty X] in
theorem old_cut (σ : Order r) (i : Fin r) {s : ℕ} (hs : s ≤ i.val)
    (x z : Tuple r X) (a : X) :
    cut σ s x (update z (σ i) a) = cut σ s x z := by
  funext j
  by_cases h : j = σ i
  · subst j; simp [cut, Nat.not_lt.mpr hs]
  · simp [cut,h]

omit [Fintype X] [Nonempty X] in
theorem new_cut (σ : Order r) (i : Fin r) (x z : Tuple r X) (a : X) :
    cut σ (i.val+1) x (update z (σ i) a) = update (cut σ i.val x z) (σ i) a := by
  funext j
  by_cases h : j = σ i
  · subst j; simp [cut]
  · have hne : (σ.symm j).val ≠ i.val := by
      intro he; exact h ((σ.symm_apply_eq).mp (Fin.ext he))
    have he : (σ.symm j).val < i.val+1 ↔ (σ.symm j).val < i.val := by omega
    simp [cut,h,he]

omit [Fintype X] [Nonempty X] in
theorem good_succ (E : Tuple r X → Prop) (σ : Order r) (i : Fin r)
    (x z : Tuple r X) (a : X) :
    Good E σ (i.val+1) x (update z (σ i) a) ↔
      Good E σ i.val x z ∧ E (cut σ i.val x z) ∧ E (update (cut σ i.val x z) (σ i) a) := by
  constructor
  · intro h
    have H : Good E σ i.val x z := by
      intro t ht
      rw [← old_cut σ i ht x z a]
      exact h t (by omega)
    exact ⟨H,H _ le_rfl,by rw [← new_cut]; exact h _ le_rfl⟩
  · rintro ⟨h,_,he⟩ t ht
    rcases eq_or_lt_of_le ht with e|h'
    · subst t; rw [new_cut]; exact he
    · rw [old_cut σ i (by omega)]; exact h _ (by omega)

variable [NeZero r]
theorem act_scan (E : Tuple r X → Prop) (c s : ℕ) (hs : s ≤ r)
    (x : Tuple r X) (f : Tuple r X → ℝ) :
    ind (E x) * av (fun y => K E c s x y * f y) =
      av (fun z => ind (Good E (rot r c) s x z) * f (cut (rot r c) s x z)) := by
  induction s generalizing f with
  | zero =>
    have h := congrFun (congrFun (unit_conv (X := Tuple r X) (fun y _ => f y)) x) x
    change ind (E x) * conv (unitK _) (fun y _ => f y) x x = _
    rw [h]; simp [Good,cut_zero,av_const]
  | succ s ih =>
    let i : Fin r := ⟨s,hs⟩
    let σ := rot r c
    let L := step E (reg r (c+s))
    have shift : av (fun y => K E c (s+1) x y * f y) =
        av (fun z => K E c s x z * av (fun y => L z y * f y)) := by
      rw [K_last]
      exact congrFun (congrFun (conv_assoc (K E c s) L (fun y _ => f y)) x) x
    rw [shift,ih (by omega)]
    rw [← av_line (fun z => ind (Good E σ (i.val+1) x z) * f (cut σ (i.val+1) x z)) (σ i)]
    apply av_eq
    intro z
    change ind (Good E σ i.val x z) *
      av (fun y => step E (σ i) (cut σ i.val x z) y * f y) = _
    rw [act_step,← mul_av]
    apply av_eq
    intro a
    rw [good_succ,new_cut,ind_and,ind_and]
    ring

theorem gate (E : Tuple r X → Prop) (c s : ℕ) (hs : 0 < s) (x y : Tuple r X) :
    ind (E x) * K E c s x y = K E c s x y := by
  by_cases h : E x
  · rw [ind_yes h,one_mul]
  · cases s with
    | zero => omega
    | succ s =>
      simp only [K,conv,step,ind_no h,zero_mul,av_const]

theorem scan (E : Tuple r X → Prop) (c : ℕ) :
    K E c r = entries (Sweep E (rot r c)) := by
  funext x y
  have h := act_scan E c r le_rfl x (fun z => unitK _ z y)
  simp only [cut_last] at h
  change ind (E x) * conv (K E c r) (unitK _) x y =
    conv (entries (Sweep E (rot r c))) (unitK _) x y at h
  rwa [conv_unit,conv_unit,gate _ _ _ (NeZero.pos r)] at h

theorem scan_zero (E : Tuple r X → Prop) {c : ℕ} (hc : r ∣ c) :
    K E c r = T E := by rw [scan,rot_zero hc]; rfl

theorem trace_eq (E : Tuple r X → Prop) (q : ℕ) :
    K E 0 (r*q) = W E q := by
  induction q with
  | zero => rw [mul_zero]; rfl
  | succ q ih =>
    rw [Nat.mul_succ,K_add,ih,Nat.zero_add,scan_zero E (dvd_mul_right r q)]
    exact (powK_last (T E) q).symm

end Tight.Turn
end

-- PART: ACore
/-! Lower bounds for partial scans from and into a thick set. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Turn
variable {r : ℕ} {X : Type} [Fintype X] [Nonempty X]

theorem next_step {E B : Tuple r X → Prop} {t v : ℝ}
    (hs : ∀ x, B x → E x) (hc : Core B t) (hv : 0 ≤ v)
    (i : Fin r) {y : Tuple r X} (hy : E y) (ho : occ i B y)
    {f : Tuple r X → ℝ} (hn : ∀ x, 0 ≤ f x) (h : ∀ x, B x → v ≤ f x) :
    v*t ≤ av (fun x => step E i y x * f x) := by
  have ht : t ≤ deg i B y := by
    obtain ⟨a,ha⟩ := ho
    have ha' := hc _ ha i
    rwa [deg_upd] at ha'
  rw [act_step]
  apply le_trans (mul_le_mul_of_nonneg_left ht hv)
  refine av_restrict (P := fun a => B (update y i a)) ?_ ?_
  · intro a; exact mul_nonneg (mul_nonneg (ind_nn _) (ind_nn _)) (hn _)
  · intro a ha
    rw [ind_yes hy,ind_yes (hs _ ha),one_mul,one_mul]; exact h _ ha

theorem prev_step {E B : Tuple r X → Prop} {t v : ℝ}
    (hs : ∀ x, B x → E x) (hc : Core B t) (hv : 0 ≤ v)
    (i : Fin r) {y : Tuple r X} (hy : E y) (ho : occ i B y)
    {f : Tuple r X → ℝ} (hn : ∀ x, 0 ≤ f x) (h : ∀ x, B x → v ≤ f x) :
    v*t ≤ av (fun x => f x * step E i x y) := by
  refine (next_step hs hc hv i hy ho hn h).trans_eq ?_
  exact av_eq fun x => by rw [step_sym,mul_comm]

variable [NeZero r]
theorem inside_leading {E B : Tuple r X → Prop} {t v : ℝ}
    (hs : ∀ x, B x → E x) (hc : Core B t) (ht : 0 ≤ t) (hv : 0 ≤ v)
    {V : Ker (Tuple r X)} (hn : ∀ x y, 0 ≤ V x y) {u : Tuple r X}
    (h : ∀ x, B x → v ≤ V x u) (c d : ℕ) {y : Tuple r X} (hy : B y) :
    v*t^d ≤ conv (K E c d) V y u := by
  induction d generalizing c y with
  | zero => rw [K,unit_conv,pow_zero,mul_one]; exact h _ hy
  | succ d ih =>
    rw [K,conv_assoc,pow_succ,← mul_assoc]
    refine next_step hs hc (by positivity) _ (hs _ hy) (in_occ hy _)
      (f := fun z => conv (K E (c+1) d) V z u) ?_ (fun _ hz => ih _ hz)
    intro z; exact av_nn fun w => mul_nonneg (K_nn _ _ _ _ _) (hn _ _)

theorem inside_trailing {E B : Tuple r X → Prop} {t v : ℝ}
    (hs : ∀ x, B x → E x) (hc : Core B t) (ht : 0 ≤ t) (hv : 0 ≤ v)
    {V : Ker (Tuple r X)} (hn : ∀ x y, 0 ≤ V x y) {u : Tuple r X}
    (h : ∀ x, B x → v ≤ V u x) (c d : ℕ) {y : Tuple r X} (hy : B y) :
    v*t^d ≤ conv V (K E c d) u y := by
  induction d generalizing y with
  | zero => rw [K,conv_unit,pow_zero,mul_one]; exact h _ hy
  | succ d ih =>
    rw [K_last,← conv_assoc,pow_succ,← mul_assoc]
    refine prev_step hs hc (by positivity) _ (hs _ hy) (in_occ hy _)
      (f := fun z => conv V (K E c d) u z) ?_ (fun _ hz => ih hz)
    intro z; exact av_nn fun w => mul_nonneg (hn _ _) (K_nn _ _ _ _ _)

theorem into_leading {E B : Tuple r X → Prop} {t v : ℝ}
    (hs : ∀ x, B x → E x) (hc : Core B t) (ht : 0 ≤ t) (hv : 0 ≤ v)
    {V : Ker (Tuple r X)} (hn : ∀ x y, 0 ≤ V x y) {u : Tuple r X}
    (h : ∀ x, B x → v ≤ V x u) (c d : ℕ) {y : Tuple r X}
    (hy : E y) (ho : occ (reg r c) B y) :
    v*t^(d+1) ≤ conv (K E c (d+1)) V y u := by
  rw [K,conv_assoc,pow_succ,← mul_assoc]
  refine next_step hs hc (by positivity) _ hy ho
    (f := fun z => conv (K E (c+1) d) V z u) ?_
    (fun _ hz => inside_leading hs hc ht hv hn h _ _ hz)
  intro z; exact av_nn fun w => mul_nonneg (K_nn _ _ _ _ _) (hn _ _)

theorem into_trailing {E B : Tuple r X → Prop} {t v : ℝ}
    (hs : ∀ x, B x → E x) (hc : Core B t) (ht : 0 ≤ t) (hv : 0 ≤ v)
    {V : Ker (Tuple r X)} (hn : ∀ x y, 0 ≤ V x y) {u : Tuple r X}
    (h : ∀ x, B x → v ≤ V u x) (c d : ℕ) {y : Tuple r X}
    (hy : E y) (ho : occ (reg r (c+d)) B y) :
    v*t^(d+1) ≤ conv V (K E c (d+1)) u y := by
  rw [K_last,← conv_assoc,pow_succ,← mul_assoc]
  refine prev_step hs hc (by positivity) _ hy ho
    (f := fun z => conv V (K E c d) u z) ?_
    (fun _ hz => inside_trailing hs hc ht hv hn h _ _ hz)
  intro z; exact av_nn fun w => mul_nonneg (hn _ _) (K_nn _ _ _ _ _)

end Tight.Turn
end

-- PART: ATelescope
/-! Phase-dependent legs, with all small degrees paid for by volume growth. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Turn
variable {r : ℕ} {X : Type} [Fintype X] [Nonempty X]

def price (r : ℕ) (a δ m : ℝ) (j : ℕ) := (a/m)^(2*r) * δ^(j-r)

theorem price_nn {a δ m : ℝ} (ha : 0 < a) (hd : 0 < δ) (hm : 0 < m) (j : ℕ) :
    0 ≤ price r a δ m j := by unfold price; positivity

theorem charge {a δ m v t : ℝ} (ha : 0 < a) (hd : 0 < δ) (hm : 0 < m)
    (_ht : 0 < t) (hv : m ≤ v) (h : δ * m^2 ≤ t * v^2)
    {j d : ℕ} (hj : r ≤ j) (hs : d ≤ r) :
    price r a δ v (j+d) ≤ price r a δ m j * t^d := by
  have hv' := hm.trans_le hv
  have h₂ : (a/v)^2 * δ ≤ (a/m)^2 * t := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg a)]
  have h₁ : a/v ≤ a/m := div_le_div_of_nonneg_left ha.le hm hv
  have e : 2*(r-d)+2*d = 2*r := by omega
  have hp (x y : ℝ) : x^(2*(r-d)) * (x^2*y)^d = x^(2*r)*y^d := by
    rw [mul_pow,← pow_mul,← mul_assoc,← pow_add,e]
  have h₃ := mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ (2*(r-d)))
    (pow_le_pow_left₀ (by positivity) h₂ d) (by positivity) (by positivity)
  rw [hp,hp] at h₃
  unfold price
  rw [show j+d-r = (j-r)+d by omega,pow_add]
  convert mul_le_mul_of_nonneg_right h₃ (pow_nonneg hd.le (j-r)) using 1 <;> ring

variable [NeZero r]
theorem choose_f (f : ℕ) (i : Fin r) :
    ∃ d : ℕ, d+1 ≤ r ∧ reg r (f+d) = i := by
  obtain ⟨d,hd⟩ := (rot r f).surjective i
  exact ⟨d.val,d.isLt,hd⟩

theorem choose_g {n g : ℕ} (hg : g+r ≤ n) (i : Fin r) :
    ∃ e : ℕ, e+1 ≤ r ∧ reg r (n-(g+(e+1))) = i := by
  obtain ⟨j,hj⟩ := (rot r (n-g-r)).surjective i
  refine ⟨r-1-j.val,by omega,?_⟩
  rw [show n-(g+(r-1-j.val+1))=n-g-r+j.val by omega]
  exact hj

def Paid (E : Tuple r X → Prop) (a δ m : ℝ) (n f g : ℕ) (u y : Tuple r X) :=
  price r a δ m f ≤ K E 0 f u y ∧ price r a δ m g ≤ K E (n-g) g y u

theorem extend {E B : Tuple r X → Prop} {a δ m v t : ℝ} {n f g d e : ℕ}
    {u y : Tuple r X} {i : Fin r}
    (ha : 0 < a) (hd : 0 < δ) (hm : 0 < m) (ht : 0 < t) (hv : m ≤ v)
    (hpay : δ * m^2 ≤ t * v^2)
    (hf : r ≤ f) (hg : r ≤ g) (hgn : g+r ≤ n)
    (hfd : d+1 ≤ r) (hge : e+1 ≤ r)
    (hi : reg r (f+d) = i) (hj : reg r (n-(g+(e+1))) = i)
    (hs : ∀ x, B x → E x) (hc : Core B t)
    (h : ∀ x, B x → Paid E a δ m n f g u x)
    (hy : E y) (ho : occ i B y) :
    Paid E a δ v n (f+(d+1)) (g+(e+1)) u y := by
  constructor
  · apply le_trans (charge ha hd hm ht hv hpay hf hfd)
    rw [K_add,zero_add]
    exact into_trailing hs hc ht.le (price_nn ha hd hm _) (K_nn _ _ _)
      (fun x hx => (h _ hx).1) f d hy (hi.symm ▸ ho)
  · apply le_trans (charge ha hd hm ht hv hpay hg hge)
    let l := n-(g+(e+1))
    have hK : K E l (g+(e+1)) = conv (K E l (e+1)) (K E (n-g) g) := by
      rw [Nat.add_comm g (e+1),K_add,show l+(e+1)=n-g by unfold l; omega]
    rw [hK]
    exact into_leading hs hc ht.le (price_nn ha hd hm _) (K_nn _ _ _)
      (fun x hx => (h _ hx).2) l e hy (hj.symm ▸ ho)

end Tight.Turn
end

-- PART: AAccess
/-! A stopping time with two, possibly unequal, access lengths. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Turn
variable {r : ℕ} {X : Type} [Fintype X] [Nonempty X]

variable [NeZero r] {M q : ℕ}
abbrev Slot (r M : ℕ) := Fin (r*M+1)

omit [NeZero r] in
theorem free_price {a δ m : ℝ} (ha : 0 < a) (hd : 0 < δ) (hm : 0 < m)
    (hb : m ≤ 1) (s : ℕ) : price r a δ 1 s ≤ price r a δ m s := by
  unfold price
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left ha.le hm hb) _) (by positivity)

theorem ramp {E F : Tuple r X → Prop} (hF : ∀ x, F x → E x)
    (c : Params r M) {u : Tuple r X} (hu : hubs F c.a u)
    (q : ℕ) :
    ∃ A : Tuple r X → Prop, (∀ x, A x → F x) ∧ c.a ≤ vol A ∧
      ∀ y, A y → Paid E c.a c.δ (vol A) (r*q) r r u y := by
  let A := AllMix F u
  have hA : c.a ≤ vol A := hu
  have hv := c.ap.trans_le hA
  refine ⟨A,fun _ h => sweep_end (mix_sweeps h).1,hA,?_⟩
  have h0 : price r c.a c.δ (vol A) r ≤ 1 := by
    rw [price,Nat.sub_self,pow_zero,mul_one]
    exact pow_le_one₀ (div_nonneg c.ap.le hv.le) ((div_le_one hv).mpr hA)
  have hq' : r ∣ r*q-r := Nat.dvd_sub (dvd_mul_right r q) (dvd_refl _)
  intro y hy
  obtain ⟨h₁,h₂⟩ := mix_sweeps hy
  unfold Paid
  rw [scan_zero _ (dvd_zero r),scan_zero _ hq']
  exact ⟨h0.trans_eq (ind_yes (sweep_mono hF h₁)).symm,
         h0.trans_eq (ind_yes (sweep_mono hF h₂)).symm⟩

theorem find_access {E F : Tuple r X → Prop} {u : Tuple r X}
    (c : Params r M) (hF : ∀ x, F x → E x) (hf : Core F c.δ)
    (hq : 2*M+2 ≤ q) (hu : hubs F c.a u) :
    ∃ f g : Slot r M, r ≤ f.val ∧ r ≤ g.val ∧
      ∃ B : Tuple r X → Prop, (∀ x, B x → E x) ∧ Core B c.η ∧ 0 < vol B ∧
        ∀ y, B y → Paid E c.a c.δ 1 (r*q) f.val g.val u y := by
  by_contra hfail
  have hr := NeZero.pos r
  have hgr := zero_lt_one.trans_le c.ge
  have aux (j : ℕ) (hj : j ≤ M) :
      ∃ f g : ℕ, r ≤ f ∧ r ≤ g ∧ f ≤ r*(j+1) ∧ g ≤ r*(j+1) ∧
        ∃ A : Tuple r X → Prop, (∀ x, A x → F x) ∧ c.a * c.g^j ≤ vol A ∧
        ∀ y, A y → Paid E c.a c.δ (vol A) (r*q) f g u y := by
    induction j with
    | zero =>
      refine ⟨r,r,le_rfl,le_rfl,by simp,by simp,?_⟩
      simpa only [pow_zero,mul_one] using ramp hF c hu q
    | succ j ih =>
      obtain ⟨f,g,h₁,h₂,h₃,h₄,A,hA,ha,hc⟩ := ih (by omega)
      have hm := (mul_pos c.ap (pow_pos hgr j)).trans_le ha
      have hlim := Nat.mul_le_mul_left r (show j+1 ≤ M by omega)
      rcases grow c hr hA hf hm with ⟨B,hB,hcore,hpos⟩|⟨B,t,i,hB,ht,_,hcore,hv,hpay⟩
      · apply False.elim
        apply hfail
        refine ⟨⟨f,by omega⟩,⟨g,by omega⟩,h₁,h₂,B,fun _ h => hF _ (hA _ (hB _ h)),
          hcore,hpos,?_⟩
        intro y hy
        have hx := hc _ (hB y hy)
        exact ⟨(free_price c.ap c.dp hm (vol_le _) _).trans hx.1,
               (free_price c.ap c.dp hm (vol_le _) _).trans hx.2⟩
      · have hgn : g+r ≤ r*q := by
          have hk := Nat.mul_le_mul_left r (show M+1 ≤ q by omega)
          rw [Nat.mul_succ] at hk
          omega
        obtain ⟨d,hd,hi⟩ := choose_f f i
        obtain ⟨e,he,hj'⟩ := choose_g hgn i
        refine ⟨f+(d+1),g+(e+1),by omega,by omega,
          by rw [Nat.mul_succ r (j+1)]; omega,
          by rw [Nat.mul_succ r (j+1)]; omega,
          (fun x => F x ∧ occ i B x),fun _ h => h.1,?_,?_⟩
        · rw [pow_succ,← mul_assoc,mul_comm _ c.g]
          exact (mul_le_mul_of_nonneg_left ha hgr.le).trans hv
        · intro y hy
          have hv' := (le_mul_of_one_le_left hm.le c.ge).trans hv
          exact extend c.ap c.dp hm ht hv' hpay h₁ h₂ hgn hd he hi hj'
            (fun _ hx => hF _ (hA _ (hB _ hx))) hcore
            (fun _ hx => hc _ (hB _ hx)) (hF _ hy.1) hy.2
  obtain ⟨_,_,_,_,_,_,_,_,ha,_⟩ := aux M le_rfl
  exact c.beyond.not_ge (ha.trans (vol_le _))

end Tight.Turn
end

-- PART: AHub
/-! One hub simultaneously avoids exceptions for every pair of lengths. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Turn
variable {r : ℕ} {X : Type} [Fintype X] [Nonempty X]

variable [NeZero r] {M q : ℕ}

def middle (E : Tuple r X → Prop) (n f g : ℕ) :=
  conv (K E (n-g) g) (K E 0 f)

omit [Nonempty X] in
theorem mid_nn (E : Tuple r X → Prop) (n f g : ℕ) (x y : Tuple r X) :
    0 ≤ middle E n f g x y := av_nn fun _ => mul_nonneg (K_nn _ _ _ _ _) (K_nn _ _ _ _ _)

def fee (r f g : ℕ) (a δ : ℝ) := price r a δ 1 g * price r a δ 1 f

omit [NeZero r] in
theorem fee_pos {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ) (f g : ℕ) :
    0 < fee r f g a δ := by unfold fee price; positivity

def bad (E : Tuple r X → Prop) (c : Params r M) (τ : ℝ) (n f g : ℕ)
    (u : Tuple r X) (z : Tuple r X × Tuple r X) :=
  price r c.a c.δ 1 f ≤ K E 0 f u z.1 ∧
  price r c.a c.δ 1 g ≤ K E (n-g) g z.2 u ∧
  middle E n f g z.2 z.1 < τ * fee r f g c.a c.δ

theorem few (E : Tuple r X → Prop) (c : Params r M) {τ : ℝ}
    (ht : 0 ≤ τ) (n f g : ℕ) :
    av (fun u => vol (bad E c τ n f g u)) ≤ τ := by
  unfold vol
  rw [av_comm]
  apply av_upper
  intro z
  by_cases h : middle E n f g z.2 z.1 < τ * fee r f g c.a c.δ
  · have h₁ : fee r f g c.a c.δ * vol (fun u => bad E c τ n f g u z)
        ≤ middle E n f g z.2 z.1 := by
      apply av_restrict
      · exact fun x => mul_nonneg (K_nn E _ _ _ _) (K_nn E _ _ _ _)
      · exact fun _ hu => mul_le_mul hu.2.1 hu.1 (price_nn c.ap c.dp one_pos _) (K_nn E _ _ _ _)
    have h₂ := h₁.trans h.le
    rw [mul_comm τ] at h₂
    exact le_of_mul_le_mul_left h₂ (fee_pos c.ap c.dp f g)
  · apply av_upper
    intro u
    rw [ind_no (show ¬ bad E c τ n f g u z from fun hu => h hu.2.2)]
    exact ht

def count (r M : ℕ) := (r*M+1)*(r*M+1)

theorem select_hub {E F : Tuple r X → Prop} (c : Params r M) {τ h : ℝ}
    (ht : 0 ≤ τ) (hh : 0 ≤ h) (hs : c.a ≤ vol (hubs F c.a))
    (hm : (count r M : ℝ) * τ < h * c.a) (n : ℕ) :
    ∃ u, hubs F c.a u ∧ ∀ i : Slot r M × Slot r M, vol (bad E c τ n i.1.val i.2.val u) ≤ h := by
  let f := fun u (i : Slot r M × Slot r M) => vol (bad E c τ n i.1.val i.2.val u)
  have he : av (fun u => ∑ i, f u i) ≤ (count r M : ℝ) * τ := by
    rw [av_sum]
    simpa only [count,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i : Slot r M × Slot r M => fun _ => few E c ht n i.1.val i.2.val)
  by_contra! hfail
  apply hm.not_ge
  refine (mul_le_mul_of_nonneg_left hs hh).trans ((av_restrict ?_ ?_).trans he)
  · exact fun u => sum_nonneg fun i _ => vol_nn _
  · intro u hu
    obtain ⟨i,hi⟩ := hfail u hu
    exact hi.le.trans (single_le_sum (f := f u) (fun j _ => vol_nn _) (mem_univ i))

def RarePair (B : Tuple r X → Prop) (V : Ker (Tuple r X)) (v : ℝ)
    (z : Tuple r X × Tuple r X) := B z.1 ∧ B z.2 ∧ V z.2 z.1 < v

theorem join_hub {E F : Tuple r X → Prop}
    (c : Params r M) {τ : ℝ} (ht : 0 ≤ τ)
    (hm : (count r M : ℝ) * τ < (c.η^r * c.η^r / 2) * c.a)
    (hF : ∀ x, F x → E x) (hf : Core F c.δ) (hs : 2*c.a ≤ vol F ^ (2^r))
    (hq : 2*M+2 ≤ q) :
    ∃ f g : ℕ, r ≤ f ∧ r ≤ g ∧ f ≤ r*M ∧ g ≤ r*M ∧ ∃ B : Tuple r X → Prop,
      (∀ x, B x → E x) ∧ Core B c.η ∧ 0 < vol B ∧
      vol (RarePair B (middle E (r*q) f g) (τ * fee r f g c.a c.δ)) ≤ c.η^r * c.η^r / 2 := by
  have hep := c.ep
  obtain ⟨u,hu,hbad⟩ := select_hub (E := E) c ht
    (by positivity) (many_hubs c.ap.le hs) hm (r*q)
  obtain ⟨f,g,h₁,h₂,B,hB,hc,hpos,hclose⟩ := find_access c hF hf hq hu
  refine ⟨f.val,g.val,h₁,h₂,Nat.le_of_lt_succ f.isLt,Nat.le_of_lt_succ g.isLt,B,hB,hc,hpos,?_⟩
  apply le_trans _ (hbad (f,g))
  exact vol_mono fun z hz => ⟨(hclose _ hz.1).1,(hclose _ hz.2.1).2,hz.2.2⟩

end Tight.Turn
end

-- PART: ALink
/-! The connector for two distinct phases. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Turn
variable {r : ℕ} {X : Type} [Fintype X] [Nonempty X]

variable [NeZero r]
def link (E : Tuple r X → Prop) (V : Ker (Tuple r X)) (c d : ℕ) :=
  conv (conv (K E c r) V) (K E d r)

omit [Nonempty X] in
theorem link_kernel (E : Tuple r X → Prop) (V : Ker (Tuple r X)) (c d : ℕ)
    (z w : Tuple r X) :
    link E V c d z w =
      av (fun p : Tuple r X × Tuple r X => K E c r z p.2 * V p.2 p.1 * K E d r p.1 w) := by
  rw [av_prod]
  unfold link conv
  simp only [av_mul]

omit [Nonempty X] in
theorem link_nn {V : Ker (Tuple r X)} (hn : ∀ x y, 0 ≤ V x y) (E : Tuple r X → Prop)
    (c d : ℕ) (x y : Tuple r X) : 0 ≤ link E V c d x y := by
  rw [link_kernel]
  exact av_nn fun _ => mul_nonneg (mul_nonneg (K_nn _ _ _ _ _) (hn _ _)) (K_nn _ _ _ _ _)

theorem link_lower {E B : Tuple r X → Prop} {η v : ℝ} {V : Ker (Tuple r X)} (c d : ℕ)
    (hn : ∀ x y, 0 ≤ V x y)
    (hs : ∀ x, B x → E x) (hcore : Core B η) (he : 0 ≤ η) (hv : 0 ≤ v)
    (hr : vol (RarePair B V v) ≤ η^r * η^r / 2) {z w : Tuple r X}
    (hz : B z) (hw : B w) :
    v * (η^r * η^r / 2) ≤ link E V c d z w := by
  let Q := fun p : Tuple r X × Tuple r X =>
    Sweep B (rot r d) p.1 w ∧ Sweep B (rot r c) z p.2
  have hQ : η^r * η^r ≤ vol Q := by
    unfold Q
    rw [vol_rect (fun x => Sweep B (rot r d) x w) (fun y => Sweep B (rot r c) z y)]
    exact mul_le_mul (hcore.backwards he (rot r d) hw) (hcore.forwards he (rot r c) hz)
      (by positivity) (vol_nn _)
  have hgood : η^r * η^r / 2 ≤ vol (fun p => Q p ∧ ¬ RarePair B V v p) :=
    le_trans (by linarith : η^r * η^r / 2 ≤ vol Q - vol (RarePair B V v)) (vol_diff _ _)
  rw [link_kernel]
  refine (mul_le_mul_of_nonneg_left hgood hv).trans (av_restrict ?_ ?_)
  · exact fun p => mul_nonneg (mul_nonneg (K_nn _ _ _ _ _) (hn _ _)) (K_nn _ _ _ _ _)
  · intro p hp
    have h₁ : K E d r p.1 w = 1 := by rw [scan]; exact ind_yes (sweep_mono hs hp.1.1)
    have h₂ : K E c r z p.2 = 1 := by rw [scan]; exact ind_yes (sweep_mono hs hp.1.2)
    rw [h₁,h₂,mul_one,one_mul]
    exact le_of_not_gt fun h => hp.2 ⟨sweep_start hp.1.1,sweep_end hp.1.2,h⟩


theorem schedule (E : Tuple r X → Prop) {q f g l : ℕ}
    (hs : (f+r)+(l+(r+g)) = r*q) :
    cycle E q = trace (conv (K E (f+r) l) (link E (middle E (r*q) f g) (r*q-g-r) f)) := by
  have he : K E 0 (r*q) = conv (conv (K E 0 f) (K E f r))
      (conv (K E (f+r) l) (conv (K E (r*q-g-r) r) (K E (r*q-g) g))) := by
    calc
      _ = K E 0 ((f+r)+(l+(r+g))) := by rw [hs]
      _ = _ := by
        rw [K_add E 0 (f+r),K_add E 0 f r,zero_add,zero_add,K_add E (f+r) l,
          K_add E (f+r+l) r g,show f+r+l+r=r*q-g by omega,show f+r+l=r*q-g-r by omega]
  rw [cycle,← trace_eq,he,trace_conv]
  simp only [link,middle,conv_assoc]

theorem trace_bound {E B : Tuple r X → Prop} {η v : ℝ} {q f g l : ℕ}
    (hs : ∀ x, B x → E x) (hcore : Core B η) (he : 0 ≤ η) (hv : 0 ≤ v)
    (hB : 0 < vol B) (hr : vol (RarePair B (middle E (r*q) f g) v) ≤ η^r * η^r / 2)
    (hl : (f+r)+(l+(r+g)) = r*q) :
    (v * (η^r * η^r / 2)) * η^l * η^r ≤ cycle E q := by
  let d := v * (η^r * η^r / 2)
  have hd : 0 ≤ d := by unfold d; positivity
  have hμ : η^r ≤ vol B := by
    obtain ⟨w,hw⟩ := vol_exists hB
    exact (hcore.forwards he (direct r) hw).trans (vol_mono fun _ h => sweep_end h)
  rw [schedule E hl]
  apply le_trans (mul_le_mul_of_nonneg_left hμ (mul_nonneg hd (by positivity : 0 ≤ η^l)))
  apply av_restrict
  · exact fun x => av_nn fun y =>
      mul_nonneg (K_nn E _ _ x y) (link_nn (mid_nn _ _ _ _) _ _ _ y x)
  · intro w hw
    have hstay : η^l ≤ av (fun z => K E (f+r) l w z * ind (B z)) := by
      have h := inside_leading hs hcore he (v := 1) zero_le_one
        (V := fun y _ => ind (B y)) (u := w) (fun y _ => ind_nn _)
        (fun _ hy => (ind_yes hy).ge) (f+r) l hw
      rw [one_mul] at h
      exact h
    apply le_trans (mul_le_mul_of_nonneg_left hstay hd)
    rw [← mul_av]
    apply av_le
    intro z
    by_cases hz : B z
    · rw [ind_yes hz,mul_one,mul_comm d]
      exact mul_le_mul_of_nonneg_left (link_lower _ _ (mid_nn _ _ _ _) hs hcore he hv hr hz hw)
        (K_nn _ _ _ _ _)
    · rw [ind_no hz,mul_zero,mul_zero]
      exact mul_nonneg (K_nn _ _ _ _ _) (link_nn (mid_nn _ _ _ _) _ _ _ _ _)

end Tight.Turn
end

-- PART: AWeak
/-! Raw estimate, uniform in the finite alphabet. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Turn
variable {r : ℕ} {X : Type} [Fintype X] [Nonempty X]

variable {q M : ℕ}

theorem lower_fee (c : Params r M) (f g : ℕ) :
    c.a^(4*r) * c.η^((g-r)+(f-r)) ≤ fee r f g c.a c.δ := by
  have ha := c.ap
  have h := pow_le_pow_left₀ c.ep.le c.de ((g-r)+(f-r))
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c.a^(4*r))).trans_eq
  unfold fee price
  rw [show 4*r = 2*r+2*r by omega,pow_add,pow_add]
  simp only [div_one]; ring

theorem weak_rates [NeZero r] {E F : Tuple r X → Prop}
    (c : Params r M) (hF : ∀ x, F x → E x) (hf : Core F c.δ)
    (hs : 2*c.a ≤ vol F ^ (2^r)) (hq : 2*M+2 ≤ q) :
    c.a^(4*r+1) * c.η^(r*(q+1)) / (8*count r M) ≤ cycle E q := by
  let τ := c.a * (c.η^r * c.η^r) / (4*count r M)
  have hmc : (0:ℝ) < count r M := by unfold count; positivity
  have hp := c.ap
  have he := c.ep
  have ht : 0 ≤ τ := by unfold τ; positivity
  have hg : (count r M:ℝ) * τ < (c.η^r * c.η^r / 2) * c.a := by
    unfold τ
    field_simp
    linarith
  obtain ⟨f,g,h₁,h₂,h₃,h₄,B,hB,hc,hpos,hexc⟩ := join_hub c ht hg hF hf hs hq
  let l := r*q - (f+r+r+g)
  have hsum : (f+r)+(l+(r+g)) = r*q := by
    have h := Nat.mul_le_mul_left r hq
    rw [Nat.mul_add,Nat.mul_left_comm r 2] at h
    unfold l; omega
  have hrs : r*(q+1) = (g-r)+(f-r)+r+r+r+r+l+r := by rw [Nat.mul_succ]; omega
  have hfe := fee_pos (r := r) c.ap c.dp f g
  apply le_trans _ (trace_bound hB hc he.le (mul_nonneg ht hfe.le) hpos hexc hsum)
  calc
    _ = (τ * (c.a^(4*r)*c.η^((g-r)+(f-r))) * (c.η^r*c.η^r/2)) * c.η^l * c.η^r := by
      rw [hrs,pow_succ]
      simp only [pow_add,τ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (lower_fee c f g) ht)
        (by positivity)) (by positivity)) (by positivity)

def raw (r q M : ℕ) (δ w : ℝ) :=
  let a := δ^(2^r)
  let η := δ*w / (64*(r:ℝ)^2)
  a^(4*r+1) * η^(r*(q+1)) / (8*count r M)

theorem weak_count (E : Tuple r X → Prop)
    (hr : 0 < r) (hm : 0 < M) (hq : 2*M+2 ≤ q)
    {δ w : ℝ} (hd : 0 < δ) (hd' : δ = vol E / (4*r))
    (hw : 0 < w) (hw' : w^M = δ^(2^r)) :
    raw r q M δ w ≤ cycle E q := by
  let _ : NeZero r := ⟨hr.ne'⟩
  have hrc : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hδ : δ ≤ 1 := by
    rw [hd']
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [vol_le E])
  have ha : δ^(2^r) ≤ 1 := pow_le_one₀ hd.le hδ
  have hwl : w ≤ 1 := by
    by_contra! hs
    exact (one_lt_pow₀ hs hm.ne').not_ge (hw' ▸ ha : w^M ≤ 1)
  let c : Params r M :=
    { a := δ^(2^r)
      η := δ*w / (64*(r:ℝ)^2)
      δ := δ
      g := 2/w
      ap := by positivity
      ep := by positivity
      dp := hd
      ge := (le_div_iff₀ hw).mpr (by linarith)
      rate := by field_simp; nlinarith
      square := by field_simp; nlinarith
      beyond := by
        rw [div_pow,← hw',mul_div_cancel₀ _ (by positivity)]
        exact one_lt_pow₀ (by norm_num : (1:ℝ)<2) hm.ne'
      de := by field_simp; nlinarith
      dl := hδ }
  obtain ⟨F,hF,hcore,hsize⟩ := prune E hd
  have hv : 2*δ ≤ vol F := by
    unfold score at hsize
    have hu := width_le E
    rw [Fintype.card_fin] at hu
    have hid : δ * (4*r) = vol E := (eq_div_iff (by positivity)).mp hd'
    linarith [mul_le_mul_of_nonneg_left hu hd.le,mul_le_mul_of_nonneg_left hrc hd.le]
  have hs : 2*c.a ≤ vol F ^ (2^r) := by
    have hpow := pow_le_pow_left₀ (by positivity) hv (2^r)
    rw [mul_pow] at hpow
    exact le_trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (by positivity : 2^r ≠ 0))
      (by positivity : 0 ≤ δ^(2^r))) hpow
  exact weak_rates c hF hcore hs hq

end Tight.Turn
end

-- PART: AAmplify
/-! Remove the host-independent loss by tensor powers. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Turn
variable {r : ℕ} {X : Type} [Fintype X] [Nonempty X]

variable {q M : ℕ}

def budget (r q M : ℕ) :=
  (2^r * (4*r+1)) * M + (M + 2^r) * (r * (q+1))

def gain (r q : ℕ) (p z : ℝ) :=
  (p^(2^r))^(4*r+1) * (p*z)^(r*(q+1))

theorem raw_scale (r q M : ℕ) (δ w p z : ℝ) :
    raw r q M (p*δ) (z*w) = raw r q M δ w * gain r q p z := by
  simp only [raw,gain,mul_pow,div_pow,pow_mul,pow_add]
  ring

theorem gain_pow {p z : ℝ} (hz : z^M = p^(2^r)) :
    gain r q p z ^ M = p ^ budget r q M := by
  unfold gain budget
  have h₁ : ((p*z)^(r*(q+1)))^M = p^((M+2^r)*(r*(q+1))) := by
    rw [← pow_mul,Nat.mul_comm _ M,pow_mul,mul_pow,hz,← pow_add,← pow_mul]
  rw [mul_pow,h₁,pow_add p (2^r*(4*r+1)*M)]
  simp only [pow_mul]

theorem weak_budget (E : Tuple r X → Prop) (hr : 0 < r) (hm : 0 < M)
    (hq : 2*M+2 ≤ q) (hp : 0 < vol E) {w : ℝ} (hw : 0 < w)
    (hw' : w^M = (1 / (4*r : ℝ))^(2^r)) :
    raw r q M (1 / (4*r)) w ^ M * vol E ^ budget r q M ≤ cycle E q ^ M := by
  let z := (vol E ^ (2^r)) ^ (M:ℝ)⁻¹
  have hz : 0 < z := by unfold z; positivity
  have hzm : z^M = vol E^(2^r) := Real.rpow_inv_natCast_pow (by positivity) hm.ne'
  have h := weak_count E hr hm hq (δ := vol E * (1 / (4*r))) (w := z*w)
    (by positivity) (by ring) (by positivity) (by rw [mul_pow,hzm,hw',mul_pow])
  have hnn : 0 ≤ raw r q M (vol E * (1 / (4*r))) (z*w) := by
    unfold raw
    dsimp
    unfold count
    positivity
  have h' := pow_le_pow_left₀ hnn h M
  rwa [raw_scale,mul_pow,gain_pow hzm] at h'

/-- The exact finite-host estimate; all powers in this version are integers. -/
theorem tight_cycle_pow (E : Tuple r X → Prop)
    (hr : 0 < r) (hm : 0 < M) (hq : 2*M+2 ≤ q) :
    vol E ^ budget r q M ≤ cycle E q ^ M := by
  rcases (vol_nn E).eq_or_lt with hp|hp
  · have hb : budget r q M ≠ 0 := by unfold budget; positivity
    rw [← hp,zero_pow hb]
    exact pow_nonneg (cycle_nn _ _) _
  let w := ((1 / (4*r : ℝ))^(2^r)) ^ (M:ℝ)⁻¹
  have hw : 0 < w := by unfold w; positivity
  have hwm : w^M = (1 / (4*r : ℝ))^(2^r) :=
    Real.rpow_inv_natCast_pow (by positivity) hm.ne'
  have hc : 0 < raw r q M (1/(4*r)) w ^ M := by
    unfold raw
    dsimp
    unfold count
    positivity
  apply amplify (by positivity) hc
  intro n
  have h := weak_budget (tensor E n) hr hm hq
    (by rw [tensor_vol]; positivity) hw hwm
  rw [tensor_vol,tensor_cycle E (by omega),← pow_mul,← pow_mul] at h
  rw [← pow_mul,← pow_mul]
  rwa [Nat.mul_comm n (budget r q M),Nat.mul_comm n M] at h

theorem tight_cycle (E : Tuple r X → Prop)
    (hr : 0 < r) (hm : 0 < M) (hq : 2*M+2 ≤ q) :
    vol E ^ ((budget r q M : ℝ)/M) ≤ vol (fun z : Fin q → Tuple r X => valid E z) := by
  rw [← cycle_eq E (by omega : 0 < q)]
  apply le_of_pow_le_pow_left₀ hm.ne' (cycle_nn E q)
  rw [div_eq_mul_inv,Real.rpow_natCast_mul (vol_nn E),Real.rpow_inv_natCast_pow
    (pow_nonneg (vol_nn E) _) hm.ne']
  exact tight_cycle_pow E hr hm hq



end Tight.Turn
end

-- PART: ABound
/-! A uniform additive error for every length; the endpoint uses
the exact same exponent object as the prior square-root theorem. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight.Turn
variable {r : ℕ} {X : Type} [Fintype X] [Nonempty X]

variable {q M : ℕ}

def extra (r : ℕ) := max (3^r) (r+(10*r+1)*2^r)

theorem pay_budget (r : ℕ) (hq : 4 ≤ q) :
    ∃ M : ℕ, 0 < M ∧ 2*M+2 ≤ q ∧ budget r q M ≤ (r*q+extra r)*M := by
  let M := (q-2)/2
  have hm : 0 < M := by unfold M; omega
  have hsmall : q+1 ≤ 6*M := by unfold M; omega
  refine ⟨M,hm,by unfold M; omega,?_⟩
  have h := Nat.mul_le_mul_left (r*2^r) hsmall
  have h' : r+(10*r+1)*2^r ≤ extra r := le_max_right _ _
  unfold budget
  nlinarith only [h, Nat.mul_le_mul_right M h']

theorem ordered_upper (E : Tuple r X → Prop) (hr : 0 < r) (hq : 2 ≤ q) :
    vol E ^ (r*q + extra r) ≤ vol (fun z : Fin q → Tuple r X => valid E z) := by
  rcases le_or_gt 4 q with h|h
  · obtain ⟨m,hm,h₁,h₂⟩ := pay_budget r h
    rw [← cycle_eq E (by omega : 0 < q)]
    apply le_of_pow_le_pow_left₀ hm.ne' (cycle_nn E q)
    rw [← pow_mul]
    exact (pow_le_pow_of_le_one (vol_nn E) (vol_le E) h₂).trans (tight_cycle_pow E hr hm h₁)
  · have hb : q^r ≤ r*q + extra r :=
      (Nat.pow_le_pow_left (show q ≤ 3 by omega) r).trans
        ((le_max_left _ _).trans (Nat.le_add_left _ _))
    exact (pow_le_pow_of_le_one (vol_nn E) (vol_le E) hb).trans (box_cycle E (by omega))

theorem hypergraph_upper (H : Finset X → Prop) (hr : 0 < r) (hq : 2 ≤ q) :
    vol (edge r H) ^ (r*q + extra r) ≤ homDensity r q H := by
  rw [hom_valid H hr]
  exact ordered_upper _ hr hq

theorem attained_upper {s : ℝ} (hs : Attained r q s) (hr : 2 ≤ r) (hq : 2 ≤ q) :
    s ≤ ((r*q + extra r : ℕ) : ℝ) := by
  obtain ⟨_,Y,inst,ny,H,ht,he⟩ := hs
  by_contra! ha
  have hs' : 0 < s := (Nat.cast_nonneg _).trans_lt ha
  have hp : 0 < vol (edge r H) := by
    rcases (vol_nn (edge r H)).eq_or_lt with h0|h0
    · rw [he,← h0,Real.zero_rpow hs'.ne'] at ht
      exact (lt_irrefl _ ht).elim
    · exact h0
  have hx := Real.rpow_lt_rpow_of_exponent_gt hp (edge_lt_one H hr) ha
  rw [← he,Real.rpow_natCast] at hx
  exact hx.not_ge (hypergraph_upper H (by omega) hq)

theorem additive_upper (hr : 2 ≤ r) (hq : 2 ≤ q) :
    sidExp r q ≤ ((r*q + extra r : ℕ) : ℝ) := by
  unfold sidExp
  by_cases h : {s : ℝ | Attained r q s}.Nonempty
  · exact csSup_le h (fun _ hs => attained_upper hs hr hq)
  · rw [Set.not_nonempty_iff_eq_empty.mp h,Real.sSup_empty]
    exact Nat.cast_nonneg _


theorem bounded_gap (hr : 3 ≤ r) (hq : 2 ≤ q) :
    (r:ℝ)*q < sidExp r q ∧ sidExp r q ≤ (r:ℝ)*q + extra r := by
  refine ⟨strict_sidExp hr hq,?_⟩
  simpa only [Nat.cast_add,Nat.cast_mul] using additive_upper (r := r) (by omega) hq

theorem triple_gap (hq : 2 ≤ q) :
    (3:ℝ)*q < sidExp 3 q ∧ sidExp 3 q ≤ (3:ℝ)*q + 251 := by
  have h := bounded_gap (r := 3) le_rfl hq
  norm_num [extra] at h
  exact h

#print axioms tight_cycle_pow
#print axioms tight_cycle
#print axioms ordered_upper
#print axioms hypergraph_upper
#print axioms additive_upper
#print axioms bounded_gap
#print axioms triple_gap

end Tight.Turn
end
