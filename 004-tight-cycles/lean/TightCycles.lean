import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Long tight cycles: finite counting and tensor amplification

AI-assisted research draft. The host is an arbitrary relation on ordered tuples.
Labels sampled for distinct positions are independent, allowing repeated values.
All averages below are finite and uniform.
-/
noncomputable section
open Finset
open scoped Classical
namespace Tight
variable {X Y : Type} [Fintype X] [Fintype Y]

def av (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X
def ind (P : Prop) : ℝ := if P then 1 else 0
def vol (P : X → Prop) := av (fun x => ind (P x))

theorem ind_yes {P : Prop} (hp : P) : ind P = 1 := ite_eq_left hp
theorem ind_no {P : Prop} (hp : ¬ P) : ind P = 0 := ite_eq_right hp
theorem ind_nn (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num
theorem ind_le (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> norm_num
theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hP : P
  · rw [ind_yes hP, ind_yes (h hP)]
  · rw [ind_no hP]; exact ind_nn _
theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases hp : P <;> simp [ind,hp]

theorem av_eq {f g : X → ℝ} (h : ∀ x, f x = g x) : av f = av g :=
  congrArg av (funext h)
theorem av_le {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)
theorem av_nn {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)
theorem av_add (f g : X → ℝ) :
    av (fun x => f x + g x) = av f + av g := by
  simp only [av,sum_add_distrib,add_div]
theorem av_sub (f g : X → ℝ) :
    av (fun x => f x - g x) = av f - av g := by
  simp only [av,sum_sub_distrib,sub_div]
theorem av_mul (f : X → ℝ) (c : ℝ) : av (fun x => f x * c) = av f * c := by
  rw [av,av,← sum_mul]; ring
theorem mul_av (c : ℝ) (f : X → ℝ) : av (fun x => c * f x) = c * av f := by
  rw [av,av,← mul_sum,mul_div_assoc]
theorem sum_over (f : X → ℝ) (c : ℝ) :
    (∑ x, f x) / c = ∑ x, f x / c := by simp only [div_eq_mul_inv,sum_mul]
theorem av_sum (f : X → Y → ℝ) : av (fun x => ∑ y, f x y) = ∑ y, av (fun x => f x y) := by
  simp only [av,← sum_over]
  rw [sum_comm]
theorem av_comm (f : X → Y → ℝ) :
    av (fun x => av (f x)) = av (fun y => av (fun x => f x y)) := by
  simp only [av,← sum_over]
  rw [sum_comm,div_div,div_div,mul_comm (Fintype.card Y : ℝ)]
theorem av_prod (f : X × Y → ℝ) :
    av f = av (fun x => av (fun y => f (x,y))) := by
  simp only [av,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_over]
  rw [div_div,mul_comm (Fintype.card Y : ℝ)]
theorem av_equiv (e : X ≃ Y) (f : Y → ℝ) : av (fun x => f (e x)) = av f := by
  rw [av,av,e.sum_comp,Fintype.card_congr e]
theorem av_congr (e : X ≃ Y) {f : X → ℝ} {g : Y → ℝ}
    (h : ∀ x, f x = g (e x)) : av f = av g := (av_eq h).trans (av_equiv e g)
theorem vol_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : vol P ≤ vol Q :=
  av_le fun x => ind_mono (h x)
theorem vol_nn (P : X → Prop) : 0 ≤ vol P := av_nn fun _ => ind_nn _
theorem vol_eq {P Q : X → Prop} (h : ∀ x, P x ↔ Q x) : vol P = vol Q :=
  congrArg vol (funext fun x => propext (h x))
theorem vol_equiv (e : X ≃ Y) (P : Y → Prop) : vol (fun x => P (e x)) = vol P :=
  av_equiv e (fun y => ind (P y))
theorem vol_congr (e : X ≃ Y) {P : X → Prop} {Q : Y → Prop}
    (h : ∀ x, P x ↔ Q (e x)) : vol P = vol Q :=
  av_congr e fun x => congrArg ind (propext (h x))
theorem vol_prod (P : X × Y → Prop) :
    vol P = av (fun x => vol (fun y => P (x,y))) := av_prod _

variable [Nonempty X]

theorem av_const (c : ℝ) : av (fun _ : X => c) = c := by
  have h := Fintype.card_pos (α := X)
  simp only [av,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)
theorem av_upper {f : X → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : av f ≤ c :=
  (av_le h).trans_eq (av_const c)
theorem av_lower {f : X → ℝ} {c : ℝ} (h : ∀ x, c ≤ f x) : c ≤ av f :=
  (av_const c).symm.trans_le (av_le h)
theorem vol_le (P : X → Prop) : vol P ≤ 1 := av_upper fun _ => ind_le _
theorem vol_pos {P : X → Prop} {x : X} (h : P x) : 0 < vol P := by
  unfold vol av
  refine div_pos (sum_pos' (fun i _ => ind_nn _) ⟨x, mem_univ _, ?_⟩) (by exact_mod_cast Fintype.card_pos (α := X))
  rw [ind_yes h]; norm_num
theorem vol_exists {P : X → Prop} (h : 0 < vol P) : ∃ x, P x := by
  by_contra! hn
  apply h.not_ge
  exact av_upper fun x => (ind_no (hn x)).le

end Tight
end

-- SECTION: TCLine

noncomputable section
open Finset Function
open scoped Classical
namespace Tight

variable {R X : Type} [Fintype R] [Fintype X]

theorem vol_diff (P Q : X → Prop) :
    vol P - vol Q ≤ vol (fun x => P x ∧ ¬ Q x) := by
  unfold vol
  rw [← av_sub]
  apply av_le
  intro x
  by_cases h : Q x
  · rw [ind_yes h]; exact le_trans (sub_nonpos.mpr (ind_le _)) (ind_nn _)
  · simp [ind,h]

theorem vol_union (P : R → X → Prop) :
    vol (fun x => ∃ i, P i x) ≤ ∑ i, vol (P i) := by
  unfold vol
  rw [← av_sum (fun x i => ind (P i x))]
  apply av_le
  intro x
  by_cases h : ∃ i, P i x
  · rw [ind_yes h]
    obtain ⟨i,hi⟩ := h
    exact (ind_yes hi).symm.trans_le (single_le_sum
      (f := fun j => ind (P j x)) (fun _ _ => ind_nn _) (mem_univ i))
  · rw [ind_no h]
    exact sum_nonneg fun _ _ => ind_nn _

theorem av_restrict {P : X → Prop} {f : X → ℝ} {d : ℝ}
    (hn : ∀ x, 0 ≤ f x) (h : ∀ x, P x → d ≤ f x) :
    d * vol P ≤ av f := by
  unfold vol
  rw [← mul_av]
  apply av_le
  intro x
  by_cases hP : P x
  · rw [ind_yes hP,mul_one]; exact h x hP
  · rw [ind_no hP,mul_zero]; exact hn x

theorem av_mask {P : X → Prop} {f : X → ℝ} {d : ℝ}
    (h : ∀ x, P x → f x ≤ d) :
    av (fun x => f x * ind (P x)) ≤ d * vol P := by
  unfold vol
  rw [← mul_av]
  apply av_le
  intro x
  by_cases hP : P x
  · rw [ind_yes hP,mul_one,mul_one]; exact h x hP
  · rw [ind_no hP,mul_zero,mul_zero]

variable [DecidableEq R]

def Flat (i : R) (P : (R → X) → Prop) :=
  ∀ x a, P (update x i a) ↔ P x

def deg (i : R) (P : (R → X) → Prop) (x : R → X) : ℝ :=
  vol (fun a => P (update x i a))

def occ (i : R) (P : (R → X) → Prop) (x : R → X) : Prop :=
  ∃ a, P (update x i a)

def Core (P : (R → X) → Prop) (δ : ℝ) : Prop := ∀ x, P x → ∀ i, δ ≤ deg i P x

omit [Fintype R] in
theorem deg_upd (P : (R → X) → Prop) (i : R) (x : R → X) (a : X) :
    deg i P (update x i a) = deg i P x := by simp only [deg,update_idem]

omit [Fintype R] [Fintype X] in
theorem occ_flat (P : (R → X) → Prop) (i : R) : Flat i (occ i P) := by
  intro x a
  simp only [occ,update_idem]

omit [Fintype R] [Fintype X] in
theorem in_occ {P : (R → X) → Prop} {x : R → X} (hx : P x) (i : R) : occ i P x :=
  ⟨x i, by simpa using hx⟩

def swapAt (i : R) : ((R → X) × X) ≃ ((R → X) × X) where
  toFun z := (update z.1 i z.2,z.1 i)
  invFun z := (update z.1 i z.2,z.1 i)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

variable [Nonempty X]

theorem av_line (f : (R → X) → ℝ) (i : R) :
    av (fun x => av (fun a => f (update x i a))) = av f := by
  have h := av_equiv (swapAt (X := X) i) (fun z => f z.1)
  rw [av_prod,av_prod] at h
  simpa only [swapAt,Equiv.coe_fn_mk,av_const] using h

theorem av_deg (i : R) (P : (R → X) → Prop) : av (deg i P) = vol P :=
  av_line (fun x => ind (P x)) i

theorem vol_line {i : R} (P : (R → X) → Prop) {Q : (R → X) → Prop} (hq : Flat i Q) :
    vol (fun x => P x ∧ Q x) = av (fun x => deg i P x * ind (Q x)) := by
  rw [← av_deg i]
  apply av_eq
  intro x
  unfold deg vol
  simp only [ind_and,hq x,av_mul]

theorem vol_line_upper {i : R} {P Q : (R → X) → Prop} {d : ℝ}
    (hq : Flat i Q) (h : ∀ x, Q x → deg i P x ≤ d) :
    vol (fun x => P x ∧ Q x) ≤ d * vol Q := by
  rw [vol_line P hq]
  exact av_mask h

theorem vol_line_lower {i : R} {P Q : (R → X) → Prop} {d : ℝ}
    (hq : Flat i Q) (h : ∀ x, Q x → d ≤ deg i P x) :
    d * vol Q ≤ vol (fun x => P x ∧ Q x) := by
  rw [vol_line P hq]
  apply av_restrict
  · exact fun x => mul_nonneg (vol_nn _) (ind_nn _)
  · intro x hx
    rw [ind_yes hx,mul_one]
    exact h x hx

theorem vol_sparse (i : R) (P : (R → X) → Prop) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    vol (fun x => P x ∧ deg i P x < ρ) ≤ ρ := by
  have hq : Flat i (fun x => deg i P x < ρ) := by
    intro x a
    simp only [deg_upd]
  exact (vol_line_upper hq (fun _ hx => le_of_lt hx)).trans
    (mul_le_of_le_one_right hρ (vol_le _))

end Tight
end

-- SECTION: TCCore

/-! Trimming lines by a variational score. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight
variable {R X : Type} [Fintype R] [DecidableEq R] [Fintype X] [Nonempty X]

def width (P : (R → X) → Prop) : ℝ := ∑ i, vol (occ i P)
def score (d : ℝ) (P : (R → X) → Prop) : ℝ := vol P - 2*d * width P

omit [Nonempty X] in
theorem width_nn (P : (R → X) → Prop) : 0 ≤ width P :=
  sum_nonneg fun _ _ => vol_nn _

theorem width_le (P : (R → X) → Prop) : width P ≤ Fintype.card R := by
  calc
    width P ≤ ∑ _ : R, (1 : ℝ) := sum_le_sum fun _ _ => vol_le _
    _ = _ := by simp

omit [Nonempty X] in
theorem width_drop {P Q : (R → X) → Prop} (hs : ∀ x, Q x → P x)
    (i : R) : vol (occ i P) - vol (occ i Q) ≤ width P - width Q := by
  unfold width
  rw [← sum_sub_distrib]
  exact single_le_sum (f := fun j => vol (occ j P) - vol (occ j Q))
    (fun j _ => sub_nonneg.mpr (vol_mono fun _ ⟨a,ha⟩ => ⟨a, hs _ ha⟩)) (mem_univ i)

theorem prune (P : (R → X) → Prop) {d : ℝ} (hd : 0 < d) :
    ∃ Q : (R → X) → Prop, (∀ x, Q x → P x) ∧ Core Q d ∧ score d P ≤ vol Q := by
  let U := univ.filter (fun Q : (R → X) → Prop => ∀ x, Q x → P x)
  have hp : P ∈ U := mem_filter.mpr ⟨mem_univ _,fun _ h => h⟩
  obtain ⟨Q,hq,hmax⟩ := exists_max_image U (score d) ⟨P,hp⟩
  have hqp : ∀ x, Q x → P x := (mem_filter.mp hq).2
  refine ⟨Q,hqp,?_,(hmax P hp).trans (sub_le_self _ (mul_nonneg (by positivity) (width_nn _)))⟩
  intro x hx i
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
  unfold score at ht
  linarith [mul_pos hd hpos,mul_le_mul_of_nonneg_left hwidth hd.le]

theorem thin_core (A : (R → X) → Prop) {ρ η : ℝ} (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hs : Fintype.card R * ρ ≤ vol A / 4)
    (ht : ∀ i, 8 * Fintype.card R * η * vol (fun x => ρ ≤ deg i A x) ≤ vol A) :
    ∃ B : (R → X) → Prop, (∀ x, B x → A x) ∧ Core B η ∧ vol A / 2 ≤ vol B := by
  let B := fun x => A x ∧ ∀ i, ρ ≤ deg i A x
  have hB : vol A - vol B ≤ Fintype.card R * ρ := by
    apply le_trans (vol_diff A B)
    apply le_trans _ ((vol_union (fun i x => A x ∧ deg i A x < ρ)).trans ?_)
    · apply vol_mono
      intro x hx
      have h : ¬ ∀ i, ρ ≤ deg i A x := fun h => hx.2 ⟨hx.1,h⟩
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact ⟨i,hx.1,hi⟩
    · simpa only [sum_const,card_univ,nsmul_eq_mul] using
        sum_le_sum (s := univ) (fun i _ => vol_sparse i A hρ)
  have hW : 8 * η * width B ≤ vol A := by
    by_cases hcard : Fintype.card R = 0
    · let _ : IsEmpty R := Fintype.card_eq_zero_iff.mp hcard
      simp only [width,sum_of_isEmpty,mul_zero]
      exact vol_nn _
    have hc : (0 : ℝ) < Fintype.card R := by exact_mod_cast Nat.pos_of_ne_zero hcard
    apply le_of_mul_le_mul_left _ hc
    unfold width
    rw [← mul_assoc, mul_sum]
    have hterm (i : R) : (Fintype.card R : ℝ) * (8*η) * vol (occ i B) ≤ vol A := by
      rw [show (Fintype.card R : ℝ) * (8*η) = 8 * Fintype.card R * η by ring]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (ht i)
      apply vol_mono
      intro x hx
      obtain ⟨a,ha⟩ := hx
      simpa only [deg_upd] using ha.2 i
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => hterm i)
  obtain ⟨C,hC,hCore,hl⟩ := prune B hη
  refine ⟨C,fun _ h => (hC _ h).1,hCore,?_⟩
  unfold score at hl
  linarith

end Tight
end

-- SECTION: TCBox

/-! Independent cloning of coordinate groups. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight
variable {R K X : Type} [Fintype R] [Fintype K] [Fintype X] [Nonempty X]

theorem pow_av (n : ℕ) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    av f ^ n ≤ av (fun x => f x ^ n) := by
  have hc := Fintype.card_pos (α := X)
  have h : (∑ _ : X, (Fintype.card X : ℝ)⁻¹) = 1 := by
    simp only [sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  simpa only [av,← mul_sum,div_eq_inv_mul] using
    Real.pow_arith_mean_le_arith_mean_pow univ _ f (fun _ _ => by positivity) h (fun x _ => hf x) n

theorem prod_ind (P : K → Prop) : ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases h : ∀ i, P i
  · simp only [ind_yes h,ind_yes (h _),prod_const_one]
  · rw [ind_no h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (ind_no hi)).symm

omit [Nonempty X] in
theorem vol_all [DecidableEq K] (P : X → Prop) :
    vol (fun z : K → X => ∀ j, P (z j)) = vol P ^ Fintype.card K := by
  simp only [vol,av,prod_ind,← Fintype.prod_sum (fun _ : K => fun x => ind (P x)),
    Fintype.card_fun,Nat.cast_pow,prod_const,card_univ,div_pow]

theorem vol_eval [DecidableEq K] (P : X → Prop) (k : K) :
    vol (fun z : K → X => P (z k)) = vol P := by
  rw [← av_deg k]
  unfold deg
  simp only [update_self,av_const]

def flipEquiv : (R → K → X) ≃ (K → R → X) :=
  ⟨fun f k i => f i k, fun g i k => g k i,fun _ => rfl,fun _ => rfl⟩

variable [DecidableEq R] [DecidableEq K]

def select (k : K) (s : Finset R) (z : R → K → X) (c : R → K) : R → X :=
  fun i => z i (if i ∈ s then c i else k)

def Box (k : K) (s : Finset R) (P : (R → X) → Prop) (z : R → K → X) : Prop :=
  ∀ c, P (select k s z c)

theorem box_empty (k : K) (P : (R → X) → Prop) :
    vol (Box k ∅ P) = vol P := by
  have h : Box k ∅ P = (fun z => P (flipEquiv z k)) := by
    funext z
    have he (c : R → K) : select k ∅ z c = flipEquiv z k := by
      funext i; simp [select,flipEquiv]
    let _ : Nonempty K := ⟨k⟩
    simp [Box,he]
  rw [h]
  exact (vol_equiv flipEquiv (fun y => P (y k))).trans (vol_eval P k)

omit [Fintype R] in
theorem box_split (k : K) {i : R} {s : Finset R} (hi : i ∉ s)
    (P : (R → X) → Prop) (z : R → K → X) :
    deg i (Box k (insert i s) P) z = deg i (Box k s P) z ^ Fintype.card K := by
  let A := fun a => ∀ c, P (update (select k s z c) i a)
  have h₀ : deg i (Box k s P) z = vol A := by
    rw [← vol_eval A k]
    apply vol_eq
    intro w
    unfold Box
    apply forall_congr'
    intro c
    suffices h : select k s (update z i w) c = update (select k s z c) i (w k) by rw [h]
    funext j
    by_cases h : j = i
    · subst j; simp [select,hi]
    · simp [select,h]
  rw [h₀,← vol_all (K := K)]
  apply vol_eq
  intro w
  constructor
  · intro h j c
    have eq : select k (insert i s) (update z i w) (update c i j) =
        update (select k s z c) i (w j) := by
      funext t
      by_cases ht : t = i
      · subst t; simp [select]
      · simp [select,ht]
    exact eq ▸ h (update c i j)
  · intro h c
    have eq : select k (insert i s) (update z i w) c =
        update (select k s z c) i (w (c i)) := by
      funext t
      by_cases ht : t = i
      · subst t; simp [select]
      · simp [select,ht]
    rw [eq]
    exact h (c i) c

theorem box_bound (k : K) (P : (R → X) → Prop) (s : Finset R) :
    vol P ^ (Fintype.card K ^ s.card) ≤ vol (Box k s P) := by
  let _ : Nonempty K := ⟨k⟩
  induction s using Finset.induction_on with
  | empty => simp only [card_empty,pow_zero,pow_one,box_empty,le_refl]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,pow_succ,pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (vol_nn _) _) ih _).trans ?_
    rw [← av_deg i,← av_deg (P := Box k (insert i s) P) i]
    exact (pow_av _ _ (fun _ => vol_nn _)).trans_eq (av_eq (fun z => (box_split k hi P z).symm))

theorem box_all (k : K) (P : (R → X) → Prop) :
    vol P ^ (Fintype.card K ^ Fintype.card R) ≤
    vol (fun z : R → K → X => ∀ c : R → K, P (fun i => z i (c i))) := by
  have h := box_bound k P univ
  rw [card_univ] at h
  apply h.trans_eq
  apply vol_eq
  intro z
  unfold Box
  apply forall_congr'
  intro c
  have hsel : select k univ z c = fun i => z i (c i) := by
    funext i; simp [select]
  rw [hsel]

end Tight
end

-- SECTION: TCSweep

/-! Sweeps, reverse sweeps, and counting by revealing one coordinate at a time. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight
abbrev Tuple (r : ℕ) (X : Type) := Fin r → X
abbrev Order (r : ℕ) := Equiv.Perm (Fin r)
abbrev direct (r : ℕ) : Order r := Equiv.refl _

variable {r : ℕ} {X : Type}

def cut (σ : Order r) (t : ℕ) (x y : Tuple r X) : Tuple r X :=
  fun j => if (σ.symm j).val < t then y j else x j

def Sweep (E : Tuple r X → Prop) (σ : Order r) (x y : Tuple r X) :=
  ∀ t, t ≤ r → E (cut σ t x y)

def back (σ : Order r) : Order r := Fin.revPerm.trans σ

theorem cut_zero (σ : Order r) (x y : Tuple r X) : cut σ 0 x y = x := by
  funext j; simp [cut]

theorem cut_last (σ : Order r) (x y : Tuple r X) : cut σ r x y = y := by
  funext j; simp [cut]

theorem cut_back (σ : Order r) (t : ℕ) (x y : Tuple r X) :
    cut (back σ) t x y = cut σ (r-t) y x := by
  funext i
  simp only [cut,back,Equiv.symm_trans_apply,Fin.revPerm_symm,Fin.revPerm_apply,Fin.val_rev]
  have h := (σ.symm i).isLt
  split_ifs <;> first | rfl | omega

theorem sweep_back (E : Tuple r X → Prop) (σ : Order r) (x y : Tuple r X) :
    Sweep E (back σ) x y ↔ Sweep E σ y x := by
  constructor
  · intro h t ht
    have H := h (r-t) (Nat.sub_le _ _)
    rwa [cut_back,Nat.sub_sub_self ht] at H
  · intro h t _
    rw [cut_back]
    exact h _ (Nat.sub_le _ _)

theorem cut_after (σ : Order r) (i : Fin r) (t : ℕ) (ht : i.val < t)
    (x y : Tuple r X) (a : X) :
    cut σ t (update x (σ i) a) y = cut σ t x y := by
  funext j
  by_cases hj : j = σ i
  · subst j; simp [cut,ht]
  · simp [cut,hj]

theorem cut_restore (σ : Order r) (i : Fin r) (x y : Tuple r X) (a : X) :
    cut σ i.val (update x (σ i) a) y = update (cut σ (i.val+1) x y) (σ i) a := by
  funext j
  by_cases hj : j = σ i
  · subst j; simp [cut]
  · have hne : (σ.symm j).val ≠ i.val := by
      intro h
      exact hj ((σ.symm_apply_eq).mp (Fin.ext h))
    have hlt : (σ.symm j).val < i.val+1 ↔ (σ.symm j).val < i.val := by omega
    simp [cut,hj,hlt]

theorem sweep_mono {E F : Tuple r X → Prop} {σ : Order r} {x y : Tuple r X}
    (h : ∀ z, E z → F z) (hxy : Sweep E σ x y) : Sweep F σ x y :=
  fun t ht => h _ (hxy t ht)

theorem sweep_start {E : Tuple r X → Prop} {σ : Order r} {x y : Tuple r X}
    (h : Sweep E σ x y) : E x := by simpa only [cut_zero] using h 0 (Nat.zero_le _)

theorem sweep_end {E : Tuple r X → Prop} {σ : Order r} {x y : Tuple r X}
    (h : Sweep E σ x y) : E y := by simpa only [cut_last] using h r le_rfl

variable [Fintype X] [Nonempty X]

theorem count_reverse (σ : Order r) (G : ℕ → Tuple r X → Prop)
    {c : ℝ} (hc : 0 ≤ c) (y : Tuple r X) (hy : G r y)
    (h : ∀ i : Fin r, ∀ z, G (i.val+1) z → c ≤ deg (σ i) (G i.val) z) :
    c^r ≤ vol (fun x => ∀ t, t ≤ r → G t (cut σ t x y)) := by
  let P := fun k x => ∀ t, t ≤ r → k ≤ t → G t (cut σ t x y)
  have step (i : Fin r) : c * vol (P (i.val+1)) ≤ vol (P i.val) := by
    rw [← av_deg (σ i) (P i.val)]
    apply av_restrict
    · exact fun _ => vol_nn _
    intro x hx
    refine (h i _ (hx _ i.isLt le_rfl)).trans ?_
    apply vol_mono
    intro a ha t ht hk
    rcases hk.eq_or_lt with e|hgt
    · subst t; rw [cut_restore]; exact ha
    · rw [cut_after σ i t hgt]
      exact hx _ ht hgt
  have aux (k : ℕ) (hk : k ≤ r) : c^(r-k) ≤ vol (P k) := by
    induction hk using Nat.decreasingInduction with
    | self =>
      rw [Nat.sub_self,pow_zero]
      apply av_lower
      intro x
      apply le_of_eq
      symm
      apply ind_yes
      intro t ht hk
      rw [Nat.le_antisymm hk ht |>.symm,cut_last]
      exact hy
    | of_succ k hk ih =>
      rw [show r-k = r-(k+1)+1 by omega,pow_succ']
      exact (mul_le_mul_of_nonneg_left ih hc).trans (step ⟨k,hk⟩)
  simpa [P] using aux 0 (Nat.zero_le _)

theorem Core.backwards {A : Tuple r X → Prop} {d : ℝ} (h : Core A d) (hd : 0 ≤ d)
    (σ : Order r) {y : Tuple r X} (hy : A y) :
    d^r ≤ vol (fun x => Sweep A σ x y) :=
  count_reverse σ (fun _ => A) hd y hy (fun i z hz => h z hz (σ i))

theorem Core.forwards {A : Tuple r X → Prop} {d : ℝ} (h : Core A d) (hd : 0 ≤ d)
    (σ : Order r) {x : Tuple r X} (hx : A x) :
    d^r ≤ vol (fun y => Sweep A σ x y) :=
  (h.backwards hd (back σ) hx).trans_eq (vol_eq (fun y => sweep_back A σ y x))

end Tight
end

-- SECTION: TCGrowth

noncomputable section
open Finset Function
open scoped Classical
namespace Tight
variable {r : ℕ} {X : Type} [Fintype X]

def expand (F A : Tuple r X → Prop) (ρ : ℝ) (i : Fin r) :=
  fun x => F x ∧ ρ ≤ deg i A x

def stage (F A : Tuple r X → Prop) (ρ : ℝ) (σ : Order r) : ℕ → Tuple r X → Prop
  | 0 => A
  | t+1 => if ht : t < r then expand F (stage F A ρ σ t) ρ (σ ⟨t, ht⟩) else F

variable [Nonempty X]

theorem expand_lower {F A : Tuple r X → Prop} {ρ d : ℝ}
    (hd : Core F d) (hs : ∀ x, A x → F x) (hp : 0 < ρ) (i : Fin r) :
    d * vol (fun x => ρ ≤ deg i A x) ≤ vol (expand F A ρ i) := by
  apply vol_line_lower (i := i) (P := F) (Q := fun x => ρ ≤ deg i A x)
  · intro x a
    simp only [deg_upd]
  · intro x hx
    obtain ⟨a,ha⟩ := vol_exists (hp.trans_le hx)
    simpa only [deg_upd] using hd _ (hs _ ha) i

theorem expand_loss {F A : Tuple r X → Prop} {ρ : ℝ}
    (hs : ∀ x, A x → F x) (hp : 0 ≤ ρ) (i : Fin r) :
    vol A ≤ vol (expand F A ρ i) + ρ := by
  rw [add_comm,← sub_le_iff_le_add]
  apply le_trans (vol_diff A (expand F A ρ i))
  apply le_trans _ (vol_sparse i A hp)
  exact vol_mono (fun _ h => ⟨h.1, lt_of_not_ge fun h' => h.2 ⟨hs _ h.1,h'⟩⟩)

omit [Nonempty X] in
theorem stage_step (F A : Tuple r X → Prop) (ρ : ℝ) (σ : Order r) (i : Fin r) :
    stage F A ρ σ (i.val+1) = expand F (stage F A ρ σ i.val) ρ (σ i) := by
  rw [stage,dite_eq_left i.isLt]

omit [Nonempty X] in
theorem stage_sub {F A : Tuple r X → Prop} (hs : ∀ x, A x → F x)
    (ρ : ℝ) (σ : Order r) (t : ℕ) (x : Tuple r X)
    (hx : stage F A ρ σ t x) : F x := by
  cases t with
  | zero => exact hs _ hx
  | succ t =>
    rw [stage] at hx
    split at hx
    · exact hx.1
    · exact hx

theorem stage_loss {F A : Tuple r X → Prop} {ρ : ℝ}
    (hs : ∀ x, A x → F x) (hp : 0 ≤ ρ) (σ : Order r)
    (t : ℕ) (ht : t+1 ≤ r) :
    vol (stage F A ρ σ 1) ≤ vol (stage F A ρ σ (t+1)) + t * ρ := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := expand_loss (stage_sub hs ρ σ (t+1)) hp (σ ⟨t+1,ht⟩)
    rw [← stage_step F A ρ σ ⟨t+1,ht⟩] at h
    push_cast
    exact (ih (by omega)).trans (by dsimp only at h; linarith)

theorem stage_reach {F A : Tuple r X → Prop} {ρ : ℝ}
    (hs : ∀ x, A x → F x) (hp : 0 ≤ ρ) (σ : Order r)
    {y : Tuple r X} (hy : stage F A ρ σ r y) :
    ρ^r ≤ vol (fun x => A x ∧ Sweep F σ x y) := by
  have h (i : Fin r) (z : Tuple r X) (hz : stage F A ρ σ (i.val+1) z) :
      ρ ≤ deg (σ i) (stage F A ρ σ i.val) z := by
    rw [stage_step] at hz
    exact hz.2
  refine (count_reverse σ _ hp y hy h).trans (vol_mono ?_)
  intro x hx
  exact ⟨by simpa only [cut_zero,stage] using hx 0 (Nat.zero_le _),
    fun t ht => stage_sub hs ρ σ t _ (hx t ht)⟩

end Tight
end

-- SECTION: TCWalk

/-! Finite transfer matrices. One step is one full natural sweep. -/
noncomputable section
open Finset
open scoped Classical
namespace Tight
abbrev Ker (X : Type) := X → X → ℝ
variable {X : Type} [Fintype X]

def conv (A B : Ker X) : Ker X := fun x y => av (fun z => A x z * B z y)
def trace (A : Ker X) := av (fun x => A x x)
def unitK (X : Type) [Fintype X] : Ker X :=
  fun x y => if x = y then Fintype.card X else 0
def entries (F : X → X → Prop) : Ker X := fun x y => ind (F x y)

def powK (A : Ker X) : ℕ → Ker X
  | 0 => unitK X
  | n+1 => conv A (powK A n)

theorem conv_assoc (A B C : Ker X) : conv (conv A B) C = conv A (conv B C) := by
  funext x y
  unfold conv
  simp only [← av_mul,← mul_av,mul_assoc]
  exact av_comm _

theorem trace_conv (A B : Ker X) : trace (conv A B) = trace (conv B A) := by
  unfold trace conv
  rw [av_comm]
  exact av_eq fun x => av_eq fun y => mul_comm _ _

theorem pow_nn {A : Ker X} (h : ∀ x y, 0 ≤ A x y) (n : ℕ) (x y : X) :
    0 ≤ powK A n x y := by
  induction n generalizing x with
  | zero => unfold powK unitK; split <;> positivity
  | succ n ih => exact av_nn fun z => mul_nonneg (h x z) (ih z)

variable [Nonempty X]
theorem conv_unit (A : Ker X) : conv A (unitK X) = A := by
  funext x y
  have hc := Fintype.card_pos (α := X)
  simp only [conv,av,unitK,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem unit_conv (A : Ker X) : conv (unitK X) A = A := by
  funext x y
  have hc := Fintype.card_pos (α := X)
  simp only [conv,av,unitK,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem powK_one (A : Ker X) : powK A 1 = A := conv_unit _

theorem powK_add (A : Ker X) (k l : ℕ) :
    powK A (k+l) = conv (powK A k) (powK A l) := by
  induction k with
  | zero => rw [zero_add,powK,unit_conv]
  | succ k ih => rw [Nat.succ_add,powK,ih,powK,conv_assoc]

theorem powK_last (A : Ker X) (k : ℕ) :
    powK A (k+1) = conv (powK A k) A := by rw [powK_add,powK_one]

def Path {n : ℕ} (F : X → X → Prop) (x y : X) (z : Fin n → X) :=
  ∀ t : Fin (n+1), F ((Fin.cons x z : Fin (n+1) → X) t) ((Fin.snoc z y : Fin (n+1) → X) t)

omit [Fintype X] [Nonempty X] in
theorem path_zero (F : X → X → Prop) (x y : X) (z : Fin 0 → X) :
    Path F x y z ↔ F x y := by
  have h : (0 : Fin 1) = Fin.last 0 := rfl
  simp only [Path,Fin.forall_fin_succ,Fin.cons_zero,Fin.forall_fin_zero,and_true]
  rw [h,Fin.snoc_last]

omit [Fintype X] [Nonempty X] in
theorem path_cons {n : ℕ} (F : X → X → Prop) (x y a : X) (z : Fin n → X) :
    Path F x y (Fin.cons a z : Fin (n+1) → X) ↔ F x a ∧ Path F a y z := by
  unfold Path
  rw [Fin.forall_fin_succ]
  simp only [← Fin.cons_snoc_eq_snoc_cons,Fin.cons_zero,Fin.cons_succ]

omit [Nonempty X] in
theorem vol_cons {n : ℕ} (P : (Fin (n+1) → X) → Prop) :
    vol P = av (fun a => vol (fun z : Fin n → X => P (Fin.cons a z))) := by
  rw [← vol_equiv (Fin.consEquiv (fun _ : Fin (n+1) => X)) P,vol_prod]
  rfl

theorem powK_path (F : X → X → Prop) (n : ℕ) (x y : X) :
    powK (entries F) (n+1) x y = vol (fun z : Fin n → X => Path F x y z) := by
  induction n generalizing x with
  | zero =>
    rw [powK_one]
    simp only [path_zero,vol,av_const,entries]
  | succ n ih =>
    rw [powK,vol_cons]
    apply av_eq
    intro a
    rw [ih]
    simp only [path_cons,entries,vol,ind_and,mul_av]

def cyclic (F : X → X → Prop) (n : ℕ) (z : Fin (n+1) → X) :=
  Path F (z 0) (z 0) (fun i => z i.succ)

theorem trace_powK (F : X → X → Prop) (n : ℕ) :
    trace (powK (entries F) (n+1)) = vol (cyclic F n) := by
  rw [vol_cons]
  unfold trace
  apply av_eq
  intro x
  simp only [powK_path,cyclic,Fin.cons_zero,Fin.cons_succ]

end Tight
end

-- SECTION: TCJoint

/-! Throw away all losses of both scans, before as well as after expansion. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight
variable {r : ℕ} {X : Type} [Fintype X] [Nonempty X]

omit [Nonempty X] in
theorem vol_or (P Q : X → Prop) : vol (fun x => P x ∨ Q x) ≤ vol P + vol Q := by
  unfold vol
  rw [← av_add]
  apply av_le
  intro x
  by_cases h : P x ∨ Q x
  · rw [ind_yes h]
    rcases h with h|h
    · rw [ind_yes h]; exact le_add_of_nonneg_right (ind_nn _)
    · rw [ind_yes h]; exact le_add_of_nonneg_left (ind_nn _)
  · rw [ind_no h]; exact add_nonneg (ind_nn _) (ind_nn _)

def dropSet (F A : Tuple r X → Prop) (ρ : ℝ) (σ : Order r) (x : Tuple r X) : Prop :=
  ∃ i : Fin r, stage F A ρ σ i.val x ∧ ¬ stage F A ρ σ (i.val+1) x

def waste (F A : Tuple r X → Prop) (ρ : ℝ) (x : Tuple r X) : Prop :=
  dropSet F A ρ (direct r) x ∨ dropSet F A ρ (back (direct r)) x

theorem drop_bound {F A : Tuple r X → Prop} (hs : ∀ x, A x → F x)
    {ρ : ℝ} (hp : 0 ≤ ρ) (σ : Order r) :
    vol (dropSet F A ρ σ) ≤ r * ρ := by
  let C := stage F A ρ σ
  have hb (i : Fin r) : vol (fun x => C i.val x ∧ ¬ C (i.val+1) x) ≤ ρ := by
    refine le_trans ?_ (vol_sparse (σ i) (C i.val) hp)
    apply vol_mono
    intro x hx
    refine ⟨hx.1, lt_of_not_ge fun hg => hx.2 ?_⟩
    unfold C
    rw [stage_step]
    exact ⟨stage_sub hs ρ σ _ _ hx.1,hg⟩
  apply le_trans (vol_union (fun i : Fin r => fun x => C i.val x ∧ ¬ C (i.val+1) x))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => hb i)

theorem waste_bound {F A : Tuple r X → Prop} (hs : ∀ x, A x → F x)
    {ρ : ℝ} (hp : 0 ≤ ρ) : vol (waste F A ρ) ≤ 2 * r * ρ := by
  unfold waste
  apply le_trans (vol_or _ _)
  exact (add_le_add (drop_bound hs hp _) (drop_bound hs hp _)).trans_eq (by ring)

omit [Nonempty X] in
theorem stage_keep {F A : Tuple r X → Prop} {ρ : ℝ} {σ : Order r}
    {x : Tuple r X} (hx : ¬ dropSet F A ρ σ x)
    {k t : ℕ} (hk : k ≤ t) (ht : t ≤ r) (h : stage F A ρ σ k x) :
    stage F A ρ σ t x := by
  induction t, hk using Nat.le_induction with
  | base => exact h
  | succ t hkt ih =>
    exact Classical.byContradiction fun he => hx ⟨⟨t,ht⟩,ih (by omega),he⟩

omit [Nonempty X] in
theorem expand_keep {F A P : Tuple r X → Prop} {ρ : ℝ} {σ : Order r}
    (hp : ∀ x, P x → A x ∧ ¬ dropSet F A ρ σ x)
    {x : Tuple r X} (hx : ¬ dropSet F A ρ σ x)
    (i : Fin r) (he : expand F P ρ i x) : stage F A ρ σ r x := by
  let j := σ.symm i
  apply stage_keep hx (k := j.val+1) j.isLt le_rfl
  rw [stage_step]
  change F x ∧ ρ ≤ deg (σ j) (stage F A ρ σ j.val) x
  rw [show σ j = i by simp [j]]
  refine ⟨he.1,he.2.trans (vol_mono ?_)⟩
  intro a ha
  have hb := hp _ ha
  exact stage_keep hb.2 (Nat.zero_le _) j.isLt.le hb.1

/-- Either the current set has a thick core, or the common successor set
of the two scans has grown. The growth parameter g has no dependence on X. -/
theorem joint_step {F A : Tuple r X → Prop} {ρ η δ g : ℝ}
    (hs : ∀ x, A x → F x) (hf : Core F δ)
    (hp : 0 < ρ) (he : 0 < η) (hg : 1 ≤ g)
    (hcost : 16 * (r:ℝ) * ρ ≤ vol A)
    (hrate : 16 * (r:ℝ) * η * g ≤ δ)
    (hA : 0 < vol A) :
    (∃ B : Tuple r X → Prop, (∀ x, B x → A x) ∧ Core B η ∧ 0 < vol B) ∨
    (∃ B : Tuple r X → Prop, (∀ x, B x → F x) ∧ g * vol A ≤ vol B ∧
      ∀ y, B y → stage F A ρ (direct r) r y ∧ stage F A ρ (back (direct r)) r y) := by
  let D := waste F A ρ
  let P := fun x => A x ∧ ¬ D x
  have hd : vol D ≤ vol A/8 := by
    have h := waste_bound hs hp.le
    dsimp only [D]
    linarith
  have hP : 7 * vol A / 8 ≤ vol P := by
    have h : vol A - vol D ≤ vol P := vol_diff A D
    linarith
  by_cases h : ∀ i : Fin r, 8 * (r:ℝ) * η * vol (fun x => ρ ≤ deg i P x) ≤ vol P
  · left
    obtain ⟨B,hB,hCore,hvol⟩ := thin_core P hp.le he
      (by rw [Fintype.card_fin]; linarith)
      (by simpa only [Fintype.card_fin] using h)
    exact ⟨B,fun _ hx => (hB _ hx).1,hCore,by linarith⟩
  · right
    push Not at h
    obtain ⟨i,hi⟩ := h
    let C := expand F P ρ i
    let B := fun x => C x ∧ ¬ D x
    refine ⟨B,fun _ h => h.1.1,?_,?_⟩
    · have hc : δ * vol (fun x => ρ ≤ deg i P x) ≤ vol C :=
        expand_lower hf (fun _ h => hs _ h.1) hp i
      have hv : vol C - vol D ≤ vol B := vol_diff C D
      have ht := mul_le_mul_of_nonneg_right hrate (vol_nn (fun x => ρ ≤ deg i P x))
      have hg0 := zero_lt_one.trans_le hg
      have h₁ := mul_le_mul_of_nonneg_left hP hg0.le
      have h₂ := mul_le_mul_of_nonneg_left hi.le hg0.le
      have h₃ := le_mul_of_one_le_left hA.le hg
      linarith
    · intro y hy
      exact ⟨expand_keep (P := P) (fun _ h => ⟨h.1,fun e => h.2 (.inl e)⟩)
          (fun e => hy.2 (.inl e)) i hy.1,
        expand_keep (P := P) (fun _ h => ⟨h.1,fun e => h.2 (.inr e)⟩)
          (fun e => hy.2 (.inr e)) i hy.1⟩

end Tight
end

-- SECTION: TCAccess

/-! Building simultaneous forward and backward access with a fixed hub. -/
noncomputable section
open Finset
open scoped Classical
namespace Tight
variable {r : ℕ} {X : Type} [Fintype X] [Nonempty X]

def T (E : Tuple r X → Prop) := entries (Sweep E (direct r))
def W (E : Tuple r X → Prop) := powK (T E)

omit [Fintype X] [Nonempty X] in
theorem t_nonneg (E : Tuple r X → Prop) (x y : Tuple r X) : 0 ≤ T E x y := ind_nn _

omit [Nonempty X] in
theorem w_nn (E : Tuple r X → Prop) (j : ℕ) (x y : Tuple r X) :
    0 ≤ W E j x y := pow_nn (t_nonneg _) j x y

def Close (E : Tuple r X → Prop) (β : ℝ) (j : ℕ) (u y : Tuple r X) : Prop :=
  β^j ≤ W E j u y ∧ β^j ≤ W E j y u

theorem extend_close {E F A : Tuple r X → Prop} {ρ : ℝ} {j : ℕ} {u y : Tuple r X}
    (hF : ∀ x, F x → E x) (hA : ∀ x, A x → F x)
    (hp : 0 ≤ ρ) (h : ∀ x, A x → Close E (ρ^r) j u x)
    (hy : stage F A ρ (direct r) r y ∧ stage F A ρ (back (direct r)) r y) :
    Close E (ρ^r) (j+1) u y := by
  constructor
  · have hcount := stage_reach hA hp _ hy.1
    unfold W
    rw [powK_last,pow_succ]
    refine (mul_le_mul_of_nonneg_left hcount (by positivity : 0 ≤ (ρ^r)^j)).trans ?_
    apply av_restrict (fun z => mul_nonneg (w_nn E j u z) (t_nonneg E z y))
    intro z hz
    have he : T E z y = 1 := ind_yes (sweep_mono hF hz.2)
    rw [he,mul_one]
    exact (h z hz.1).1
  · have hcount := stage_reach hA hp _ hy.2
    unfold W
    rw [powK,pow_succ]
    refine (mul_le_mul_of_nonneg_left hcount (by positivity : 0 ≤ (ρ^r)^j)).trans ?_
    apply av_restrict (fun z => mul_nonneg (t_nonneg E y z) (w_nn E j z u))
    intro z hz
    have he : T E y z = 1 := ind_yes (sweep_mono hF ((sweep_back _ _ _ _).mp hz.2))
    rw [he,one_mul]
    exact (h z hz.1).2

structure Rates (r M : ℕ) where
  a : ℝ
  ρ : ℝ
  η : ℝ
  δ : ℝ
  g : ℝ
  ap : 0 < a
  rp : 0 < ρ
  ep : 0 < η
  dp : 0 < δ
  ge : 1 ≤ g
  cost : 16 * (r:ℝ) * ρ ≤ a
  rate : 16 * (r:ℝ) * η * g ≤ δ
  beyond : 1 < a * g^M

theorem access {M : ℕ} {E F : Tuple r X → Prop} {u : Tuple r X}
    (c : Rates r M) (hF : ∀ x, F x → E x) (hf : Core F c.δ)
    (start : ∃ A : Tuple r X → Prop, (∀ x, A x → F x) ∧ c.a ≤ vol A ∧
      ∀ y, A y → Close E (c.ρ^r) 1 u y) :
    ∃ k : Fin M, ∃ B : Tuple r X → Prop, (∀ x, B x → F x) ∧
      Core B c.η ∧ 0 < vol B ∧ ∀ y, B y → Close E (c.ρ^r) (k.val+1) u y := by
  by_contra hfail
  have aux (j : ℕ) (hj : j ≤ M) :
      ∃ A : Tuple r X → Prop, (∀ x, A x → F x) ∧ c.a * c.g^j ≤ vol A ∧
        ∀ y, A y → Close E (c.ρ^r) (j+1) u y := by
    induction j with
    | zero => simpa only [pow_zero,mul_one] using start
    | succ j ih =>
      obtain ⟨A,hA,ha,hc⟩ := ih (by omega)
      have hp := (le_mul_of_one_le_right c.ap.le (one_le_pow₀ c.ge (n := j))).trans ha
      rcases joint_step hA hf c.rp c.ep c.ge (c.cost.trans hp) c.rate (c.ap.trans_le hp)
          with ⟨B,hB,hcore,hpos⟩|⟨B,hB,hsize,hreach⟩
      · exact False.elim (hfail ⟨⟨j,hj⟩,B,fun _ h => hA _ (hB _ h),hcore,hpos,
          fun _ h => hc _ (hB _ h)⟩)
      · refine ⟨B,hB,?_,fun _ h => extend_close hF hA c.rp.le hc (hreach _ h)⟩
        rw [pow_succ,← mul_assoc,mul_comm _ c.g]
        exact (mul_le_mul_of_nonneg_left ha (zero_le_one.trans c.ge)).trans hsize
  obtain ⟨A,_,ha,_⟩ := aux M le_rfl
  exact c.beyond.not_ge (ha.trans (vol_le _))

end Tight
end

-- SECTION: TCSeed

/-! A single two-fold box supplies the common starts. -/
noncomputable section
open Finset
open scoped Classical
namespace Tight
variable {r : ℕ} {X : Type} [Fintype X] [Nonempty X]

def twoEquiv : Tuple r X × Tuple r X ≃ (Fin r → Bool → X) where
  toFun z i b := if b then z.2 i else z.1 i
  invFun z := (fun i => z i false,fun i => z i true)
  left_inv := by intro z; simp
  right_inv := by intro z; funext i b; cases b <;> rfl

def AllMix (F : Tuple r X → Prop) (u y : Tuple r X) : Prop :=
  ∀ c : Fin r → Bool, F (fun i => if c i then y i else u i)

def hubs (F : Tuple r X → Prop) (a : ℝ) (u : Tuple r X) := a ≤ vol (AllMix F u)

theorem seed_mass (F : Tuple r X → Prop) :
    vol F ^ (2^r) ≤ av (fun u => vol (AllMix F u)) := by
  have h := box_all false F
  rw [Fintype.card_bool,Fintype.card_fin] at h
  rw [← vol_equiv twoEquiv,vol_prod] at h
  exact h

theorem many_hubs {F : Tuple r X → Prop} {a : ℝ} (ha : 0 ≤ a)
    (h : 2*a ≤ vol F ^ (2^r)) : a ≤ vol (hubs F a) := by
  have he : av (fun u => vol (AllMix F u)) ≤ vol (hubs F a) + a := by
    calc
      _ ≤ av (fun u => ind (hubs F a u) + a) := by
        apply av_le
        intro u
        by_cases hu : hubs F a u
        · rw [ind_yes hu]; exact (vol_le _).trans (le_add_of_nonneg_right ha)
        · rw [ind_no hu,zero_add]; exact le_of_not_ge hu
      _ = _ := by rw [av_add,av_const]; rfl
  linarith [seed_mass F]

omit [Fintype X] [Nonempty X] in
theorem mix_sweeps {F : Tuple r X → Prop} {u y : Tuple r X}
    (h : AllMix F u y) :
    Sweep F (direct r) u y ∧ Sweep F (direct r) y u := by
  constructor
  · intro t _
    unfold cut
    simpa only [decide_eq_true_eq] using h (fun i => decide (((direct r).symm i).val < t))
  · intro t _
    have he : (fun i => if decide (¬ ((direct r).symm i).val < t) then y i else u i) =
        cut (direct r) t y u := by
      funext i
      simp only [cut,decide_eq_true_eq,ite_not]
    exact he ▸ h (fun i => decide (¬ ((direct r).symm i).val < t))

theorem hub_start {E F : Tuple r X → Prop} {a β : ℝ} {u : Tuple r X}
    (hF : ∀ x, F x → E x) (hu : hubs F a u) (hb : β ≤ 1) :
    ∃ A : Tuple r X → Prop, (∀ x, A x → F x) ∧ a ≤ vol A ∧
      ∀ y, A y → Close E β 1 u y := by
  refine ⟨AllMix F u,fun _ h => sweep_end (mix_sweeps h).1,hu,?_⟩
  intro y hy
  unfold Close W
  rw [pow_one,powK_one]
  exact ⟨hb.trans_eq (ind_yes (sweep_mono hF (mix_sweeps hy).1)).symm,
    hb.trans_eq (ind_yes (sweep_mono hF (mix_sweeps hy).2)).symm⟩

end Tight
end

-- SECTION: TCHubs

/-! Use one hub, chosen before the final sweep count is known. -/
noncomputable section
open Finset
open scoped Classical
namespace Tight
variable {r : ℕ} {X : Type} [Fintype X] [Nonempty X]

def Bad (E : Tuple r X → Prop) (β τ : ℝ) (j : ℕ) (u : Tuple r X)
    (z : Tuple r X × Tuple r X) : Prop :=
  β^j ≤ W E j u z.1 ∧ β^j ≤ W E j z.2 u ∧ W E (j+j) z.2 z.1 < τ * (β^j * β^j)

theorem few_bad (E : Tuple r X → Prop) {β τ : ℝ} (hb : 0 < β) (ht : 0 ≤ τ) (j : ℕ) :
    av (fun u => vol (Bad E β τ j u)) ≤ τ := by
  unfold vol
  rw [av_comm]
  apply av_upper
  intro z
  by_cases h : W E (j+j) z.2 z.1 < τ * (β^j * β^j)
  · have h₁ : (β^j * β^j) * vol (fun u => Bad E β τ j u z) ≤ W E (j+j) z.2 z.1 := by
      unfold W
      rw [powK_add]
      apply av_restrict
      · exact fun x => mul_nonneg (w_nn E _ _ _) (w_nn E _ _ _)
      · exact fun _ hu => mul_le_mul hu.2.1 hu.1 (by positivity) (w_nn E _ _ _)
    have h₂ := h₁.trans h.le
    rw [mul_comm τ] at h₂
    exact le_of_mul_le_mul_left h₂ (by positivity : 0 < β^j * β^j)
  · apply av_upper
    intro u
    rw [ind_no (show ¬ Bad E β τ j u z from fun hu => h hu.2.2)]
    exact ht

theorem choose_hub {M : ℕ} {E F : Tuple r X → Prop} {a β τ h : ℝ}
    (hb : 0 < β) (ht : 0 ≤ τ) (hh : 0 ≤ h) (hs : a ≤ vol (hubs F a))
    (hm : M * τ < h * a) :
    ∃ u, hubs F a u ∧ ∀ i : Fin M, vol (Bad E β τ (i.val+1) u) ≤ h := by
  let f := fun u (i : Fin M) => vol (Bad E β τ (i.val+1) u)
  have he : av (fun u => ∑ i, f u i) ≤ M * τ := by
    rw [av_sum]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i : Fin M => fun _ => few_bad E hb ht (i.val+1))
  by_contra! hfail
  apply hm.not_ge
  refine (mul_le_mul_of_nonneg_left hs hh).trans ((av_restrict ?_ ?_).trans he)
  · exact fun u => sum_nonneg fun i _ => vol_nn _
  · intro u hu
    obtain ⟨i,hi⟩ := hfail u hu
    exact hi.le.trans (single_le_sum (f := f u) (fun j _ => vol_nn _) (mem_univ i))

def Rare (E B : Tuple r X → Prop) (j : ℕ) (v : ℝ) (z : Tuple r X × Tuple r X) : Prop :=
  B z.1 ∧ B z.2 ∧ W E j z.2 z.1 < v

theorem hub_core {M : ℕ} {E F : Tuple r X → Prop}
    (c : Rates r M) {τ : ℝ} (ht : 0 ≤ τ)
    (hm : M * τ < (c.η^r * c.η^r / 2) * c.a)
    (hb : c.ρ^r ≤ 1) (hF : ∀ x, F x → E x)
    (hf : Core F c.δ) (hs : 2*c.a ≤ vol F ^ (2^r)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ M ∧ ∃ B : Tuple r X → Prop,
      (∀ x, B x → E x) ∧ Core B c.η ∧ 0 < vol B ∧
      vol (Rare E B (j+j) (τ * ((c.ρ^r)^j * (c.ρ^r)^j))) ≤ c.η^r * c.η^r / 2 := by
  have hep := c.ep
  have hp := c.rp
  obtain ⟨u,hu,hbad⟩ := choose_hub (E := E) (β := c.ρ^r) (by positivity) ht
    (by positivity) (many_hubs c.ap.le hs) hm
  obtain ⟨k,B,hB,hc,hpos,hclose⟩ := access c hF hf (hub_start hF hu hb)
  refine ⟨k.val+1,by omega,k.isLt,B,fun _ h => hF _ (hB _ h),hc,hpos,?_⟩
  apply le_trans _ (hbad k)
  exact vol_mono fun z hz => ⟨(hclose _ hz.1).1,(hclose _ hz.2.1).2,hz.2.2⟩

end Tight
end

-- SECTION: TCClose

/-! The closing segments cost only a pair of one-step endpoint choices. -/
noncomputable section
open Finset
open scoped Classical
namespace Tight
variable {r : ℕ} {X : Type} [Fintype X] [Nonempty X]

omit [Nonempty X] in
theorem vol_rect (P Q : X → Prop) :
    vol (fun z : X × X => P z.1 ∧ Q z.2) = vol P * vol Q := by
  simp only [vol,av_prod,ind_and,mul_av,av_mul]

theorem bridge_kernel (E : Tuple r X → Prop) (k : ℕ) (z w : Tuple r X) :
    W E ((1+k)+1) z w =
      av (fun v : Tuple r X × Tuple r X => T E z v.2 * W E k v.2 v.1 * T E v.1 w) := by
  unfold W
  rw [powK_last,powK_add,powK_one,av_prod]
  unfold conv
  simp only [av_mul]

theorem bridge_lower {E B : Tuple r X → Prop} {η v : ℝ} {k : ℕ}
    (hs : ∀ x, B x → E x) (hcore : Core B η) (he : 0 ≤ η) (hv : 0 ≤ v)
    (hr : vol (Rare E B k v) ≤ η^r * η^r / 2) {z w : Tuple r X}
    (hz : B z) (hw : B w) :
    v * (η^r * η^r / 2) ≤ W E ((1+k)+1) z w := by
  let Q := fun p : Tuple r X × Tuple r X =>
    Sweep B (direct r) p.1 w ∧ Sweep B (direct r) z p.2
  have hQ : η^r * η^r ≤ vol Q := by
    unfold Q
    rw [vol_rect (fun x => Sweep B (direct r) x w) (fun y => Sweep B (direct r) z y)]
    exact mul_le_mul (hcore.backwards he (direct r) hw) (hcore.forwards he (direct r) hz)
      (by positivity) (vol_nn _)
  have hgood : η^r * η^r / 2 ≤ vol (fun p => Q p ∧ ¬ Rare E B k v p) :=
    le_trans (by linarith : η^r * η^r / 2 ≤ vol Q - vol (Rare E B k v)) (vol_diff _ _)
  rw [bridge_kernel]
  refine (mul_le_mul_of_nonneg_left hgood hv).trans (av_restrict ?_ ?_)
  · exact fun p => mul_nonneg (mul_nonneg (t_nonneg _ _ _) (w_nn _ _ _ _)) (t_nonneg _ _ _)
  · intro p hp
    have h₁ : T E p.1 w = 1 := ind_yes (sweep_mono hs hp.1.1)
    have h₂ : T E z p.2 = 1 := ind_yes (sweep_mono hs hp.1.2)
    rw [h₁,h₂,mul_one,one_mul]
    exact le_of_not_gt fun h => hp.2 ⟨sweep_start hp.1.1,sweep_end hp.1.2,h⟩

theorem stay {E B : Tuple r X → Prop} {η : ℝ}
    (hs : ∀ x, B x → E x) (hcore : Core B η) (he : 0 ≤ η)
    (l : ℕ) {w : Tuple r X} (hw : B w) :
    (η^r)^l ≤ av (fun z => W E l w z * ind (B z)) := by
  induction l generalizing w with
  | zero =>
    have h := congrFun (congrFun (unit_conv (X := Tuple r X)
        (fun z _ => ind (B z))) w) w
    rw [pow_zero]
    exact (ind_yes hw).symm.trans_le h.ge
  | succ l ih =>
    have hrow := hcore.forwards he (direct r) hw
    rw [pow_succ]
    apply le_trans (mul_le_mul_of_nonneg_left hrow (by positivity : 0 ≤ (η^r)^l))
    simp only [W,powK,conv,← av_mul]
    rw [av_comm]
    apply av_restrict
    · exact fun y => av_nn fun z =>
        mul_nonneg (mul_nonneg (t_nonneg E w y) (w_nn E l y z)) (ind_nn _)
    · intro y hy
      have ht : T E w y = 1 := ind_yes (sweep_mono hs hy)
      simp only [ht,one_mul]
      exact ih (sweep_end hy)

theorem trace_lower {E B : Tuple r X → Prop} {η v : ℝ} {k : ℕ}
    (hs : ∀ x, B x → E x) (hcore : Core B η) (he : 0 ≤ η) (hv : 0 ≤ v)
    (hB : 0 < vol B) (hr : vol (Rare E B k v) ≤ η^r * η^r / 2) (l : ℕ) :
    (v * (η^r * η^r / 2)) * (η^r)^l * η^r ≤ trace (W E (l+((1+k)+1))) := by
  let d := v * (η^r * η^r / 2)
  have hd : 0 ≤ d := by unfold d; positivity
  have hμ : η^r ≤ vol B := by
    obtain ⟨w,hw⟩ := vol_exists hB
    exact (hcore.forwards he (direct r) hw).trans (vol_mono fun _ h => sweep_end h)
  unfold W
  rw [powK_add]
  apply le_trans (mul_le_mul_of_nonneg_left hμ (mul_nonneg hd (by positivity : 0 ≤ (η^r)^l)))
  apply av_restrict
  · exact fun x => av_nn fun y => mul_nonneg (w_nn E _ x y) (w_nn E _ y x)
  · intro w hw
    apply le_trans (mul_le_mul_of_nonneg_left (stay hs hcore he l hw) hd)
    rw [← mul_av]
    apply av_le
    intro z
    by_cases hz : B z
    · rw [ind_yes hz,mul_one,mul_comm d]
      exact mul_le_mul_of_nonneg_left (bridge_lower hs hcore he hv hr hz hw) (w_nn _ _ _ _)
    · rw [ind_no hz,mul_zero,mul_zero]
      exact mul_nonneg (w_nn E _ _ _) (w_nn E _ _ _)

end Tight
end

-- SECTION: TCWeak

/-! The weak estimate has only a host-independent factor left to remove. -/
noncomputable section
open Finset
open scoped Classical
namespace Tight
variable {r q M : ℕ} {X : Type} [Fintype X] [Nonempty X]

def cycle (E : Tuple r X → Prop) (q : ℕ) := trace (W E q)

omit [Nonempty X] in
theorem cycle_nn (E : Tuple r X → Prop) (q : ℕ) : 0 ≤ cycle E q :=
  av_nn fun x => w_nn E q x x

theorem weak_rates {E F : Tuple r X → Prop} (c : Rates r M) {τ : ℝ}
    (ht : 0 ≤ τ) (hm : M * τ < (c.η^r * c.η^r / 2) * c.a)
    (hb : c.ρ ≤ 1) (he : c.η ≤ 1) (hF : ∀ x, F x → E x)
    (hf : Core F c.δ) (hs : 2*c.a ≤ vol F ^ (2^r)) (hq : 2*M+2 ≤ q) :
    τ * (c.ρ^r)^(2*M) * c.η^(r*q) / 2 ≤ cycle E q := by
  have hp := c.rp
  have hep := c.ep
  have hb' := pow_le_one₀ hp.le hb (n := r)
  obtain ⟨j,hj,hjm,B,hB,hc,hpos,hr⟩ := hub_core c ht hm hb' hF hf hs
  let l := q - ((1+(j+j))+1)
  have hd : l + ((1+(j+j))+1) = q := by unfold l; omega
  have hlj : l+3 ≤ q := by omega
  have h₁ := pow_le_pow_of_le_one (by positivity : 0 ≤ c.ρ^r) hb' (by omega : j+j ≤ 2*M)
  have h₂ := pow_le_pow_of_le_one hep.le he (Nat.mul_le_mul_left r hlj)
  have h := trace_lower hB hc hep.le (by positivity : 0 ≤ τ*((c.ρ^r)^j*(c.ρ^r)^j)) hpos hr l
  rw [hd] at h
  apply le_trans _ h
  calc
    _ ≤ τ * (c.ρ^r)^(j+j) * c.η^(r*(l+3)) / 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left h₁ ht) h₂ (by positivity) (by positivity))
        (by norm_num)
    _ = _ := by rw [pow_add,pow_mul,pow_add]; ring

def raw (r q M : ℕ) (δ w : ℝ) :=
  let a := δ^(2^r)
  let ρ := a / (16*r)
  let η := δ*w / (32*r)
  let τ := a * (η^r * η^r) / (4*M)
  τ * (ρ^r)^(2*M) * η^(r*q) / 2

theorem weak_count (E : Tuple r X → Prop)
    (hr : 0 < r) (hm : 0 < M) (hq : 2*M+2 ≤ q)
    {δ w : ℝ} (hd : 0 < δ) (hd' : δ = vol E / (4*r))
    (hw : 0 < w) (hw' : w^M = δ^(2^r)) :
    raw r q M δ w ≤ cycle E q := by
  have hrc : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hmc : (0 : ℝ) < M := by positivity
  have hδ : δ ≤ 1 := by
    rw [hd']
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [vol_le E])
  have ha : δ^(2^r) ≤ 1 := pow_le_one₀ hd.le hδ
  have hwl : w ≤ 1 := by
    by_contra! hs
    exact (one_lt_pow₀ hs hm.ne').not_ge (hw' ▸ ha : w^M ≤ 1)
  let c : Rates r M :=
    { a := δ^(2^r)
      ρ := δ^(2^r) / (16*r)
      η := δ*w / (32*r)
      δ := δ
      g := 2/w
      ap := by positivity
      rp := by positivity
      ep := by positivity
      dp := hd
      ge := (le_div_iff₀ hw).mpr (by linarith)
      cost := by field_simp; exact le_rfl
      rate := by field_simp; linarith
      beyond := by
        rw [div_pow,← hw',mul_div_cancel₀ _ (by positivity)]
        exact one_lt_pow₀ (by norm_num : (1:ℝ)<2) hm.ne' }
  have hb : c.ρ ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < 16*r)).mpr (by linarith)
  have he : c.η ≤ 1 :=
    (div_le_iff₀ (by positivity : (0:ℝ) < 32*r)).mpr
      (by linarith [mul_le_of_le_one_right hd.le hwl])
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
  let τ := c.a * (c.η^r * c.η^r) / (4*M)
  have hp := c.ap
  have hep := c.ep
  have ht : 0 ≤ τ := by unfold τ; positivity
  have hg : M * τ < (c.η^r * c.η^r / 2) * c.a := by
    unfold τ
    field_simp
    linarith
  exact weak_rates c ht hg hb he hF hcore hs hq

end Tight
end

-- SECTION: TCTensor

/-! The actual cyclic relation, block-word interpretation, and tensor powers. -/
noncomputable section
open Finset
open scoped Classical
namespace Tight
variable {r q h : ℕ} {X : Type}

def cycSucc {q : ℕ} (i : Fin q) : Fin q :=
  if h : i.val+1 < q then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

/-- Every window of r letters is one of these cuts of consecutive r-blocks.
Register j always contains a letter from position j modulo r. -/
def valid (E : Tuple r X → Prop) (z : Fin q → Tuple r X) :=
  ∀ i : Fin q, ∀ t, t ≤ r → E (cut (direct r) t (z i) (z (cycSucc i)))

def tensor (E : Tuple r X → Prop) (h : ℕ) (x : Tuple r (Fin h → X)) :=
  ∀ a, E (fun i => x i a)

theorem cyclic_valid (E : Tuple r X → Prop) (z : Fin (q+1) → Tuple r X) :
    cyclic (Sweep E (direct r)) q z ↔ valid E z := by
  let u := fun j : Fin q => z j.succ
  have h₀ : (Fin.cons (z 0) u : Fin (q+1) → Tuple r X) = z := by
    funext t
    cases t using Fin.cases with
    | zero => exact Fin.cons_zero _ _
    | succ i => exact Fin.cons_succ _ _ _
  have h₁ : (Fin.snoc u (z 0) : Fin (q+1) → Tuple r X) = fun t => z (cycSucc t) := by
    funext t
    cases t using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      congr 1
      simp [cycSucc]
    | cast i =>
      rw [Fin.snoc_castSucc]
      exact congrArg z (show i.succ = cycSucc i.castSucc by
        apply Fin.ext
        simp [cycSucc,i.isLt])
  change (∀ t : Fin (q+1), Sweep E (direct r)
    ((Fin.cons (z 0) u : Fin (q+1) → Tuple r X) t)
    ((Fin.snoc u (z 0) : Fin (q+1) → Tuple r X) t)) ↔ _
  rw [h₀,h₁]
  rfl

def splitWord (q r h : ℕ) (X : Type) :
    (Fin q → Tuple r (Fin h → X)) ≃ (Fin h → Fin q → Tuple r X) :=
  ⟨fun z a i j => z i j a, fun w i j a => w a i j, fun _ => rfl, fun _ => rfl⟩

theorem cut_split (x y : Tuple r (Fin h → X)) (t : ℕ) (a : Fin h) :
    (fun i => cut (direct r) t x y i a) =
      cut (direct r) t (fun i => x i a) (fun i => y i a) := by
  funext j
  unfold cut
  split <;> rfl

theorem valid_tensor (E : Tuple r X → Prop) (z : Fin q → Tuple r (Fin h → X)) :
    valid (tensor E h) z ↔ ∀ a, valid E (splitWord q r h X z a) := by
  constructor
  · intro hv a i t ht
    have hh := hv i t ht a
    rw [cut_split] at hh
    exact hh
  · intro hv i t ht a
    rw [cut_split]
    exact hv a i t ht

variable [Fintype X] [Nonempty X]

theorem cycle_valid (E : Tuple r X → Prop) (q : ℕ) :
    cycle E (q+1) = vol (fun z : Fin (q+1) → Tuple r X => valid E z) :=
  (trace_powK (Sweep E (direct r)) q).trans (vol_eq (cyclic_valid E))

omit [Nonempty X] in
theorem tensor_vol (E : Tuple r X → Prop) (h : ℕ) :
    vol (tensor E h) = vol E ^ h := by
  have hv := vol_all (K := Fin h) E
  rw [Fintype.card_fin] at hv
  exact (vol_equiv flipEquiv (fun z : Fin h → Tuple r X => ∀ i, E (z i))).trans hv

theorem tensor_cycle (E : Tuple r X → Prop) (hq : 0 < q) (h : ℕ) :
    cycle (tensor E h) q = cycle E q ^ h := by
  cases q with
  | zero => omega
  | succ q =>
    rw [cycle_valid,cycle_valid]
    have hv := vol_all (K := Fin h) (fun z : Fin (q+1) → Tuple r X => valid E z)
    rw [Fintype.card_fin] at hv
    exact (vol_congr (splitWord _ _ _ _) (fun z => valid_tensor E z)).trans hv

end Tight
end

-- SECTION: TCExponent

/-! Rational exponent and removal of all constant losses. -/
noncomputable section
open Finset
open scoped Classical
namespace Tight
variable {r q M : ℕ} {X : Type} [Fintype X] [Nonempty X]

def budget (r q M : ℕ) :=
  2^r * M + (M + 2^r) * (r * (q+2)) + ((2^r * r) * (2*M)) * M

def gain (r q M : ℕ) (p z : ℝ) :=
  p^(2^r) * (p*z)^(r*(q+2)) * ((p^(2^r))^r)^(2*M)

theorem raw_scale (r q M : ℕ) (δ w p z : ℝ) :
    raw r q M (p*δ) (z*w) = raw r q M δ w * gain r q M p z := by
  simp only [raw,gain,mul_pow,div_pow,pow_mul,pow_add]
  ring

theorem gain_pow {p z : ℝ} (hz : z^M = p^(2^r)) :
    gain r q M p z ^ M = p ^ budget r q M := by
  unfold gain budget
  have h₁ : ((p*z)^(r*(q+2)))^M = p^((M+2^r)*(r*(q+2))) := by
    rw [← pow_mul,Nat.mul_comm _ M,pow_mul,mul_pow,hz,← pow_add,← pow_mul]
  rw [mul_pow,mul_pow,h₁,pow_add,pow_add]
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
    positivity
  have h' := pow_le_pow_left₀ hnn h M
  rwa [raw_scale,mul_pow,gain_pow hzm] at h'

theorem amplify {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : ∀ n : ℕ, c * a^n ≤ b^n) : a ≤ b := by
  by_contra! hlt
  have h1 := (div_lt_one ha).mpr hlt
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hc h1
  rw [div_pow] at hn
  exact hn.not_ge ((le_div_iff₀ (pow_pos ha n)).mpr (h n))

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
    positivity
  apply amplify (by positivity) hc
  intro n
  have h := weak_budget (tensor E n) hr hm hq
    (by rw [tensor_vol]; positivity) hw hwm
  rw [tensor_vol,tensor_cycle E (by omega),← pow_mul,← pow_mul] at h
  rw [← pow_mul,← pow_mul]
  rwa [Nat.mul_comm n (budget r q M),Nat.mul_comm n M] at h

#print axioms tight_cycle_pow
end Tight
end

-- SECTION: TCBounds
noncomputable section
open Finset
open scoped Classical
namespace Tight
variable {r q M : ℕ} {X : Type} [Fintype X] [Nonempty X]

theorem cycle_eq (E : Tuple r X → Prop) (hq : 0 < q) :
    cycle E q = vol (fun z : Fin q → Tuple r X => valid E z) := by
  cases q with
  | zero => omega
  | succ k => exact cycle_valid E k

theorem tight_cycle (E : Tuple r X → Prop)
    (hr : 0 < r) (hm : 0 < M) (hq : 2*M+2 ≤ q) :
    vol E ^ ((budget r q M : ℝ)/M) ≤ vol (fun z : Fin q → Tuple r X => valid E z) := by
  rw [← cycle_eq E (by omega : 0 < q)]
  apply le_of_pow_le_pow_left₀ hm.ne' (cycle_nn E q)
  rw [div_eq_mul_inv,Real.rpow_natCast_mul (vol_nn E),Real.rpow_inv_natCast_pow
    (pow_nonneg (vol_nn E) _) hm.ne']
  exact tight_cycle_pow E hr hm hq

def C (r : ℕ) := 8*r*2^r + 2*r + 2^r

theorem sqrt_budget (r : ℕ) (hq : 16 ≤ q) :
    2 * Nat.sqrt q + 2 ≤ q ∧
    budget r q (Nat.sqrt q) ≤ (r*q + C r * Nat.sqrt q) * Nat.sqrt q := by
  let m := Nat.sqrt q
  have hm : 4 ≤ m := Nat.le_sqrt.mpr hq
  have hu : m^2 ≤ q := by rw [sq]; exact Nat.le_sqrt.mp le_rfl
  have hv : q < (m+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt q
  have h₀ : 2*m+2 ≤ q := by nlinarith
  have h₁ : q+2 ≤ 6*m^2 := by nlinarith
  have h₂ : m ≤ m^2 := by nlinarith
  refine ⟨h₀,?_⟩
  change budget r q m ≤ (r*q + C r * m) * m
  unfold budget C
  nlinarith only [Nat.mul_le_mul_left (r*2^r) h₁,Nat.mul_le_mul_left (2*r+2^r) h₂]

theorem tight_cycle_sqrt (E : Tuple r X → Prop) (hr : 0 < r) (hq : 16 ≤ q) :
    vol E ^ (r*q + C r * Nat.sqrt q) ≤ vol (fun z : Fin q → Tuple r X => valid E z) := by
  have hm : 0 < Nat.sqrt q := Nat.sqrt_pos.mpr (by omega)
  obtain ⟨h₁,h₂⟩ := sqrt_budget r hq
  rw [← cycle_eq E (by omega : 0 < q)]
  apply le_of_pow_le_pow_left₀ hm.ne' (cycle_nn E q)
  rw [← pow_mul]
  exact (pow_le_pow_of_le_one (vol_nn E) (vol_le E) h₂).trans (tight_cycle_pow E hr hm h₁)

end Tight
end

-- SECTION: TCHyper

/-! Simple-uniform host interpretation and the exponent upper bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Tight
variable {r q : ℕ} {X : Type} [Fintype X] [Nonempty X]

/-- Orderings of the r-element edges. Only r-sets affect this definition. -/
def edge (r : ℕ) (H : Finset X → Prop) (x : Tuple r X) : Prop :=
  Function.Injective x ∧ H (univ.image x)

def window (z : Fin q → Tuple r X) (i : Fin q) (j : Fin r) : Tuple r X :=
  fun a => if a.val < j.val then z (cycSucc i) a else z i a

/-- A label assignment in r-letter blocks, with every length-r cyclic
window mapped onto an edge. No global injectivity is required. -/
def IsHom (H : Finset X → Prop) (z : Fin q → Tuple r X) :=
  ∀ i : Fin q, ∀ j : Fin r, edge r H (window z i j)

omit [Fintype X] [Nonempty X] in
theorem valid_iff_hom (H : Finset X → Prop) (z : Fin q → Tuple r X) (hr : 0 < r) :
    valid (edge r H) z ↔ IsHom H z := by
  constructor
  · intro h i j
    exact h i j.val j.isLt.le
  · intro h i t ht
    rcases ht.eq_or_lt with e|e
    · subst t
      rw [cut_last]
      have h0 : window z (cycSucc i) ⟨0,hr⟩ = z (cycSucc i) := by
        funext a; simp [window]
      exact h0 ▸ h (cycSucc i) ⟨0,hr⟩
    · exact h i ⟨t,e⟩

def homDensity (r q : ℕ) (H : Finset X → Prop) :=
  vol (fun z : Fin q → Tuple r X => IsHom H z)

omit [Nonempty X] in
theorem hom_valid (H : Finset X → Prop) (hr : 0 < r) :
    homDensity r q H = vol (fun z : Fin q → Tuple r X => valid (edge r H) z) :=
  vol_eq fun z => (valid_iff_hom H z hr).symm

theorem hypergraph_upper (H : Finset X → Prop) (hr : 0 < r) (hq : 16 ≤ q) :
    vol (edge r H) ^ (r*q + C r * Nat.sqrt q) ≤ homDensity r q H := by
  rw [hom_valid H hr]
  exact tight_cycle_sqrt _ hr hq

theorem lee_upper (H : Finset X → Prop) (hq : 16 ≤ q) :
    vol (edge 3 H) ^ (3*q + 206 * Nat.sqrt q) ≤ homDensity 3 q H :=
  hypergraph_upper H (by decide) hq

theorem edge_lt_one (H : Finset X → Prop) (hr : 2 ≤ r) : vol (edge r H) < 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h : ¬ edge r H (fun _ => x) := fun h =>
    Nat.zero_ne_one (congrArg Fin.val
      (h.1 (a₁ := ⟨0,by omega⟩) (a₂ := ⟨1,by omega⟩) rfl))
  have hp := vol_pos (P := fun y => ¬ edge r H y) (x := fun _ => x) h
  have hs : vol (edge r H) + vol (fun y => ¬ edge r H y) ≤ 1 := by
    unfold vol
    rw [← av_add]
    apply av_upper
    intro y
    by_cases he : edge r H y <;> simp [he,ind]
  linarith

/-- Nonnegative exponents attained at some nonempty finite simple host. -/
def Attained (r q : ℕ) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (H : Finset X → Prop),
    0 < homDensity r q H ∧ homDensity r q H = vol (edge r H) ^ s

/-- Lee, Definition 1.2, over nonempty finite simple hosts. -/
def sidExp (r q : ℕ) := sSup {s : ℝ | Attained r q s}

theorem attained_upper {s : ℝ} (hs : Attained r q s) (hr : 2 ≤ r) (hq : 16 ≤ q) :
    s ≤ ((r*q + C r * Nat.sqrt q : ℕ) : ℝ) := by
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

theorem sidExp_upper (hr : 2 ≤ r) (hq : 16 ≤ q) :
    sidExp r q ≤ ((r*q + C r * Nat.sqrt q : ℕ) : ℝ) := by
  unfold sidExp
  by_cases h : {s : ℝ | Attained r q s}.Nonempty
  · exact csSup_le h (fun _ hs => attained_upper hs hr hq)
  · rw [Set.not_nonempty_iff_eq_empty.mp h,Real.sSup_empty]
    exact Nat.cast_nonneg _

#print axioms tight_cycle
#print axioms tight_cycle_sqrt
#print axioms hypergraph_upper
#print axioms lee_upper
#print axioms sidExp_upper
end Tight
end

-- SECTION: TCUpperLimit

noncomputable section
namespace Tight

/-- Upper half of the asymptotic formula, with uniformity fixed arbitrarily. -/
theorem sidExp_eps (r : ℕ) (hr : 2 ≤ r) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, ∀ q : ℕ, L ≤ q → sidExp r q ≤ (r + ε) * q := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((C r : ℝ) / ε)
  refine ⟨k*k+16,fun q hq => ?_⟩
  have hk' : k ≤ Nat.sqrt q := Nat.le_sqrt.mpr (by omega)
  have hs : Nat.sqrt q * Nat.sqrt q ≤ q := Nat.le_sqrt.mp le_rfl
  have hkr : (k : ℝ) ≤ Nat.sqrt q := by exact_mod_cast hk'
  have hsr : (Nat.sqrt q : ℝ) * Nat.sqrt q ≤ q := by exact_mod_cast hs
  have hc := ((div_lt_iff₀ he).mp hk).le.trans (mul_le_mul_of_nonneg_right hkr he.le)
  apply (sidExp_upper hr (by omega : 16 ≤ q)).trans
  push_cast
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (Nat.sqrt q)),
    mul_le_mul_of_nonneg_left hsr he.le]

theorem lee_61_upper {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, ∀ q : ℕ, L ≤ q → sidExp 3 q ≤ (3 + ε) * q := by
  simpa only [Nat.cast_ofNat] using sidExp_eps 3 (by decide) he

#print axioms sidExp_eps
#print axioms lee_61_upper
end Tight
end

-- SECTION: TCRing

/-! The incidence ring of r-windows, including length 2r. -/
noncomputable section
open Finset
open scoped Classical
namespace Tight
abbrev Pos (q r : ℕ) := Fin q × Fin r
variable {r q : ℕ} {X : Type}

def row (i : Pos q r) (a : Fin r) : Pos q r :=
  (if a.val < i.2.val then cycSucc i.1 else i.1, a)

def segment (i : Pos q r) : Finset (Pos q r) := univ.image (row i)

def nxt (i : Pos q r) : Pos q r :=
  (if i.2.val+1 < r then i.1 else cycSucc i.1, cycSucc i.2)

theorem cycSucc_inj {a b : Fin q} (h : cycSucc a = cycSucc b) : a = b := by
  apply Fin.ext
  have he := congrArg Fin.val h
  unfold cycSucc at he
  split_ifs at he <;> dsimp only at he <;> omega

theorem cycSucc_ne (hq : 2 ≤ q) (a : Fin q) : cycSucc a ≠ a := by
  intro h
  have he := congrArg Fin.val h
  unfold cycSucc at he
  split at he <;> dsimp only at he <;> omega

theorem nxt_inj : Function.Injective (nxt (q := q) (r := r)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have h₂ : cycSucc a = cycSucc b := congrArg Prod.snd h
  have h₁ := congrArg Prod.fst h
  obtain rfl := cycSucc_inj h₂
  simp only [nxt] at h₁
  split at h₁
  · rw [h₁]
  · rw [cycSucc_inj h₁]

def turn (q r : ℕ) : Equiv.Perm (Pos q r) :=
  Equiv.ofBijective nxt (Finite.injective_iff_bijective.mp nxt_inj)

theorem nxt_ne (hr : 2 ≤ r) (i : Pos q r) : nxt i ≠ i :=
  fun h => cycSucc_ne hr i.2 (congrArg Prod.snd h)

theorem cycSucc_val (i : Fin r) : (cycSucc i).val =
    if i.val+1 < r then i.val+1 else 0 := by
  unfold cycSucc; split <;> simp_all

theorem nxt_two (hr : 3 ≤ r) (i : Pos q r) : nxt (nxt i) ≠ i := by
  intro h
  have h₂ : cycSucc (cycSucc i.2) = i.2 := congrArg Prod.snd h
  have he := congrArg Fin.val h₂
  simp only [cycSucc_val] at he
  split_ifs at he <;> omega

theorem row_inj (i : Pos q r) : Function.Injective (row i) :=
  fun _ _ h => congrArg Prod.snd h

theorem seg_card (i : Pos q r) : (segment i).card = r := by
  rw [segment,card_image_of_injective _ (row_inj i),card_univ,Fintype.card_fin]

theorem row_mem (i : Pos q r) (a : Fin r) : row i a ∈ segment i :=
  mem_image.mpr ⟨a,mem_univ _,rfl⟩

theorem seg_self (i : Pos q r) : i ∈ segment i := by
  simpa [row] using row_mem i i.2

theorem row_of_mem {i x : Pos q r} (h : x ∈ segment i) : row i x.2 = x := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  rfl

theorem row_move (i : Pos q r) (a : Fin r) (h : a ≠ i.2) : row (nxt i) a = row i a := by
  have he : a.val ≠ i.2.val := fun hh => h (Fin.ext hh)
  have hn := i.2.isLt
  refine Prod.ext ?_ rfl
  simp only [row,nxt,cycSucc_val]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem row_shift (hq : 2 ≤ q) (i : Pos q r) :
    row (nxt i) i.2 ≠ row i i.2 := by
  intro h
  have h₁ := congrArg Prod.fst h
  have hne := cycSucc_ne hq i.1
  unfold row nxt at h₁
  dsimp only at h₁
  have aux := i.2.isLt
  by_cases hc : i.2.val+1 < r
  · simp only [hc,ite_true,cycSucc,dite_eq_left] at h₁
    simp at h₁
    exact hne h₁
  · have hv : (cycSucc i.2).val = 0 := by simp [cycSucc,hc]
    simp [hc,hv] at h₁
    exact hne h₁

theorem row_nxt_mem (hr : 2 ≤ r) (i : Pos q r) :
    nxt i ∈ segment i := by
  have h := row_move i (cycSucc i.2) (cycSucc_ne hr _)
  have hk : row (nxt i) (cycSucc i.2) = nxt i := row_of_mem (seg_self _)
  exact (h.symm.trans hk) ▸ row_mem i (cycSucc i.2)

end Tight
end

-- SECTION: TCNeighbor

noncomputable section
open Finset
open scoped Classical
namespace Tight
variable {r q : ℕ}

theorem near_lt (hq : 2 ≤ q) (i j : Pos q r) (k : Fin r)
    (hij : i.2.val < j.2.val) (h : ∀ a, a ≠ k → row i a = row j a) :
    (k = i.2 ∧ nxt i = j) ∨ (k = j.2 ∧ nxt j = i) := by
  have h₁ (a : Fin r) (ha : a ≠ k) :
      (if a.val < i.2.val then cycSucc i.1 else i.1) =
      (if a.val < j.2.val then cycSucc j.1 else j.1) :=
    congrArg Prod.fst (h a ha)
  by_cases hb : i.1 = j.1
  · have hk : k = i.2 := by
      by_contra hne
      have hh := h₁ i.2 (Ne.symm hne)
      simp [hij,hb] at hh
      exact cycSucc_ne hq _ hh.symm
    have hnext : i.2.val+1 = j.2.val := by
      by_contra hne
      let a : Fin r := ⟨i.2.val+1,by omega⟩
      have ha : a ≠ k := by rw [hk]; exact fun e => by have he := congrArg Fin.val e; dsimp [a] at he; omega
      have hh := h₁ a ha
      have hs : a.val < j.2.val := by dsimp [a]; omega
      have hl : ¬ a.val < i.2.val := by dsimp [a]; omega
      simp [hl,hs,hb] at hh
      exact cycSucc_ne hq _ hh.symm
    left
    refine ⟨hk,Prod.ext ?_ ?_⟩
    · simp only [nxt,show i.2.val+1 < r by omega,ite_true,hb]
    · apply Fin.ext
      simp only [nxt,cycSucc_val,hnext,j.2.isLt,ite_true]
  · have hk : k = j.2 := by
      by_contra hne
      have hh := h₁ j.2 (Ne.symm hne)
      simp [not_lt.mpr hij.le,hb] at hh
    have hlast : ¬ j.2.val+1 < r := by
      intro hlt
      let a : Fin r := ⟨j.2.val+1,hlt⟩
      have ha : a ≠ k := by rw [hk]; exact fun e => by have he := congrArg Fin.val e; dsimp [a] at he; omega
      have hh := h₁ a ha
      have h₃ : ¬ a.val < j.2.val := by dsimp [a]; omega
      have h₄ : ¬ a.val < i.2.val := by dsimp [a]; omega
      simp [h₃,h₄,hb] at hh
    have hzero : i.2.val = 0 := by
      by_contra hn
      let a : Fin r := ⟨0,by omega⟩
      have ha : a ≠ k := by rw [hk]; exact fun e => by have he := congrArg Fin.val e; dsimp [a] at he; omega
      have hh := h₁ a ha
      have h₃ : a.val < j.2.val := by dsimp [a]; omega
      have h₄ : a.val < i.2.val := by dsimp [a]; omega
      simp only [h₃,h₄,ite_true] at hh
      exact hb (cycSucc_inj hh)
    have hii : i.2 ≠ k := fun e => hij.ne (congrArg Fin.val (e.trans hk))
    have hh := h₁ i.2 hii
    simp [hij] at hh
    right
    refine ⟨hk,Prod.ext ?_ ?_⟩
    · simp only [nxt,hlast,ite_false,hh]
    · apply Fin.ext
      simp only [nxt,cycSucc_val,hlast,ite_false,hzero]

theorem near (hr : 2 ≤ r) (hq : 2 ≤ q) (i j : Pos q r) (k : Fin r)
    (hne : i ≠ j) (h : ∀ a, a ≠ k → row i a = row j a) :
    (k = i.2 ∧ nxt i = j) ∨ (k = j.2 ∧ nxt j = i) := by
  rcases lt_trichotomy i.2.val j.2.val with hs|hs|hs
  · exact near_lt hq i j k hs h
  · have hh := congrArg Prod.fst (h (cycSucc k) (cycSucc_ne hr k))
    simp only [row,hs] at hh
    split at hh
    · exact (hne (Prod.ext (cycSucc_inj hh) (Fin.ext hs))).elim
    · exact (hne (Prod.ext hh (Fin.ext hs))).elim
  · exact (near_lt hq j i k hs (fun a ha => (h a ha).symm)).symm

theorem seg_inj (hr : 2 ≤ r) (hq : 2 ≤ q) :
    Function.Injective (segment (q := q) (r := r)) := by
  intro i j h
  by_contra hn
  have ht (a : Fin r) : row i a = row j a :=
    row_of_mem (h.symm ▸ row_mem j a)
  rcases near hr hq i j i.2 hn (fun a _ => ht a) with ⟨_,he⟩|⟨_,he⟩
  · exact row_shift hq i (he ▸ (ht i.2).symm)
  · exact row_shift hq j (he ▸ ht j.2)

theorem seg_near (hr : 2 ≤ r) (hq : 2 ≤ q) {i j x : Pos q r}
    (hne : i ≠ j) (hx : x ∈ segment i) (hs : (segment i).erase x ⊆ segment j) :
    (x = i ∧ nxt i = j) ∨ (x = row i j.2 ∧ nxt j = i) := by
  have h (a : Fin r) (ha : a ≠ x.2) : row i a = row j a := by
    have hn : row i a ≠ x := fun h => ha (congrArg Prod.snd h)
    exact (row_of_mem (hs (mem_erase.mpr ⟨hn,row_mem _ _⟩))).symm
  rcases near hr hq i j x.2 hne h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · left
    exact ⟨(row_of_mem hx).symm.trans ((congrArg (row i) h₁).trans (row_of_mem (seg_self i))),h₂⟩
  · exact .inr ⟨(row_of_mem hx).symm.trans (congrArg (row i) h₁),h₂⟩

end Tight
end

-- SECTION: TCFace

noncomputable section
open Finset
open scoped Classical
namespace Tight
variable {r q : ℕ}

def prv (i : Pos q r) := (turn q r).symm i

@[simp] theorem nxt_prv (i : Pos q r) : nxt (prv i) = i := (turn q r).apply_symm_apply i
@[simp] theorem prv_nxt (i : Pos q r) : prv (nxt i) = i := (turn q r).symm_apply_apply i

def rim (i : Pos q r) := row i (prv i).2

theorem rim_mem (i : Pos q r) : rim i ∈ segment i := row_mem _ _

theorem rim_ne (hr : 2 ≤ r) (i : Pos q r) : rim i ≠ i := by
  intro h
  have he := congrArg Prod.snd h
  change (prv i).2 = i.2 at he
  have hi : cycSucc (prv i).2 = i.2 := congrArg Prod.snd (nxt_prv i)
  exact cycSucc_ne hr i.2 (he ▸ hi)

theorem nxt_not_rim (hr : 3 ≤ r) (i : Pos q r) : nxt i ≠ rim i := by
  intro h
  have he : cycSucc i.2 = (prv i).2 := congrArg Prod.snd h
  have hi : cycSucc (prv i).2 = i.2 := congrArg Prod.snd (nxt_prv i)
  have aux := (congrArg cycSucc he).trans hi
  have eq := congrArg Fin.val aux
  simp only [cycSucc_val] at eq
  split_ifs at eq <;> omega

def right (i : Pos q r) := (segment i).erase i
def left (i : Pos q r) := (segment i).erase (rim i)

theorem right_eq (i : Pos q r) : right i = left (nxt i) := by
  unfold right left rim
  rw [prv_nxt]
  ext x
  constructor
  · intro hx
    obtain ⟨hne,hm⟩ := mem_erase.mp hx
    have hk : x.2 ≠ i.2 := by
      intro h
      exact hne ((row_of_mem hm).symm.trans ((congrArg (row i) h).trans (row_of_mem (seg_self _))))
    have he : row (nxt i) x.2 = x := (row_move i _ hk).trans (row_of_mem hm)
    exact mem_erase.mpr ⟨fun ha => hk (by have h₁ := congrArg Prod.snd ha; exact h₁), he ▸ row_mem (nxt i) x.2⟩
  · intro hx
    obtain ⟨hne,hm⟩ := mem_erase.mp hx
    have hk : x.2 ≠ i.2 := fun h =>
      hne ((row_of_mem hm).symm.trans (congrArg (row (nxt i)) h))
    have he : row i x.2 = x := (row_move i _ hk).symm.trans (row_of_mem hm)
    exact mem_erase.mpr ⟨fun ha => hk (congrArg Prod.snd ha),he ▸ row_mem i x.2⟩

theorem border {i : Pos q r} : right i ⊆ segment (nxt i) := by
  rw [right_eq]
  exact erase_subset _ _

theorem border' {i : Pos q r} : left i ⊆ segment (prv i) := by
  have h := right_eq (prv i)
  rw [nxt_prv] at h
  rw [← h]
  exact erase_subset _ _

theorem share_tip (hr : 2 ≤ r) (hq : 2 ≤ q) {i j x : Pos q r}
    (hne : i ≠ j) (hx : x ∈ segment i) (hs : (segment i).erase x ⊆ segment j) :
    (x = i ∧ nxt i = j) ∨ (x = rim i ∧ prv i = j) := by
  rcases seg_near hr hq hne hx hs with h|⟨he,hj⟩
  · exact .inl h
  · have hk : prv i = j := by rw [← hj,prv_nxt]
    exact .inr ⟨he.trans (by rw [rim,hk]),hk⟩

theorem cyc_closed (P : Fin q → Prop) (h : ∀ i, P i → P (cycSucc i))
    {i : Fin q} (hi : P i) (j : Fin q) : P j := by
  have hq := i.isLt
  have hzero : P ⟨0,by omega⟩ := by
    let rec aux (k : ℕ) (hk : k < q) : P ⟨k,hk⟩ → P ⟨0,by omega⟩ := by
      by_cases ht : k+1 < q
      · exact fun hs => aux (k+1) ht (by simpa [cycSucc,ht] using h _ hs)
      · exact fun hs => by simpa [cycSucc,ht] using h _ hs
    termination_by q-k
    exact aux _ i.isLt hi
  have aux (k : ℕ) (hk : k < q) : P ⟨k,hk⟩ := by
    induction k with
    | zero => exact hzero
    | succ k ih => simpa [cycSucc,hk] using h _ (ih (by omega))
  exact aux _ j.isLt

theorem ring_closed (P : Pos q r → Prop) (h : ∀ i, P i → P (nxt i))
    {i : Pos q r} (hi : P i) (j : Pos q r) : P j := by
  have hr := i.2.isLt
  let o : Fin r := ⟨0,by omega⟩
  let Q := fun a => P (a,o)
  let rec step (a : Fin q) (k : ℕ) (hk : k < r) : P (a,⟨k,hk⟩) → Q (cycSucc a) := by
    by_cases ht : k+1 < r
    · exact fun hs => step a (k+1) ht (by simpa [nxt,cycSucc,ht] using h _ hs)
    · exact fun hs => by simpa [nxt,cycSucc,ht,Q,o] using h _ hs
  termination_by r-k
  have hz : Q (cycSucc i.1) := step i.1 _ i.2.isLt hi
  have base (a : Fin q) : Q a := cyc_closed Q (fun x => step x _ o.isLt) hz a
  have aux (k : ℕ) (hk : k < r) : P (j.1,⟨k,hk⟩) := by
    induction k with
    | zero => exact base _
    | succ k ih => simpa [nxt,cycSucc,hk] using h _ (ih (by omega))
  exact aux _ j.2.isLt

end Tight
end

-- SECTION: TCTags

/-! A tag is a vertex of the pattern. A lifted edge with valid tags
uses exactly two sets of signs, indexed by the two exposed faces. -/
noncomputable section
open Finset
open scoped Classical
namespace Tight
variable {r q : ℕ} {X : Type}

def region (f : Pos q r → X) (i : Pos q r) : Finset X :=
  (segment i).image f

theorem region_card {f : Pos q r → X} (hf : Function.Injective f) (i : Pos q r) :
    (region f i).card = r := by rw [region,card_image_of_injective _ hf,seg_card]

theorem region_ne (hr : 2 ≤ r) (hq : 2 ≤ q) {f : Pos q r → X}
    (hf : Function.Injective f) {i j : Pos q r} (hne : i ≠ j) :
    ¬ region f i ⊆ region f j := by
  intro hs
  have he := eq_of_subset_of_card_le hs (by rw [region_card hf,region_card hf])
  apply hne
  apply seg_inj hr hq
  exact image_injective hf he

theorem region_erase {f : Pos q r → X} (hf : Function.Injective f)
    (i x : Pos q r) :
    (region f i).erase (f x) = ((segment i).erase x).image f :=
  (image_erase hf _ _).symm

structure Keys (π : X → Pos q r) (S : Finset X) where
  node : Pos q r
  a : X
  b : X
  tagged : S.image π = segment node
  inj : Set.InjOn π ↑S
  mem_a : a ∈ S
  mem_b : b ∈ S
  tag_a : π a = node
  tag_b : π b = rim node

variable {π : X → Pos q r} {S : Finset X}

theorem Keys.ne (u : Keys π S) (hr : 2 ≤ r) : u.a ≠ u.b := by
  intro h
  exact rim_ne hr u.node (u.tag_b.symm.trans ((congrArg π h.symm).trans u.tag_a))

theorem Keys.unique (hr : 2 ≤ r) (hq : 2 ≤ q) (u v : Keys π S) : u = v := by
  have h := seg_inj hr hq (u.tagged.symm.trans v.tagged)
  have ha := u.inj u.mem_a v.mem_a (u.tag_a.trans (h.trans v.tag_a.symm))
  have hb := u.inj u.mem_b v.mem_b (u.tag_b.trans ((congrArg rim h).trans v.tag_b.symm))
  cases u
  cases v
  simp only at h ha hb
  subst_vars
  rfl

def parts (π : X → Pos q r) (S : Finset X) : Finset (Finset X) :=
  if h : Nonempty (Keys π S) then
    let u := Classical.choice h
    {S.erase u.a,S.erase u.b}
  else {S}

def coeff (π : X → Pos q r) (o : Pos q r) (S : Finset X) : ℝ :=
  if h : Nonempty (Keys π S) then
    if (Classical.choice h).node = o then -1 else 1
  else 1

theorem parts_keys (hr : 2 ≤ r) (hq : 2 ≤ q) (u : Keys π S) :
    parts π S = {S.erase u.a,S.erase u.b} := by
  have h : Nonempty (Keys π S) := ⟨u⟩
  rw [parts,dite_eq_left h]
  exact congrArg (fun v : Keys π S => ({S.erase v.a,S.erase v.b} : Finset _))
    (Keys.unique hr hq _ _)

theorem coeff_keys (hr : 2 ≤ r) (hq : 2 ≤ q) (u : Keys π S) (o : Pos q r) :
    coeff π o S = if u.node = o then -1 else 1 := by
  have h : Nonempty (Keys π S) := ⟨u⟩
  rw [coeff,dite_eq_left h,Keys.unique hr hq (Classical.choice h) u]

theorem parts_nonempty (π : X → Pos q r) (S : Finset X) : (parts π S).Nonempty := by
  unfold parts
  split <;> simp

theorem parts_sub {D : Finset X} (hd : D ∈ parts π S) : D ⊆ S := by
  unfold parts at hd
  split at hd
  · simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl <;> exact erase_subset _ _
  · simpa using (mem_singleton.mp hd).subset

theorem coeff_square (π : X → Pos q r) (o : Pos q r) (S : Finset X) :
    coeff π o S * coeff π o S = 1 := by
  unfold coeff
  split_ifs <;> norm_num

def Shared (π : X → Pos q r) (f : Pos q r → X) (J : Finset (Pos q r)) :=
  ∀ i ∈ J, ∀ D ∈ parts π (region f i), ∃ j ∈ J, i ≠ j ∧ D ∈ parts π (region f j)

theorem Shared.active {f : Pos q r → X} {J : Finset (Pos q r)}
    (h : Shared π f J) (hr : 2 ≤ r) (hq : 2 ≤ q) (hf : Function.Injective f)
    {i : Pos q r} (hi : i ∈ J) : Nonempty (Keys π (region f i)) := by
  by_contra hn
  have hx : region f i ∈ parts π (region f i) := by
    rw [parts,dite_eq_right hn]
    exact mem_singleton_self _
  obtain ⟨j,_,hne,hj⟩ := h i hi _ hx
  exact region_ne hr hq hf hne (parts_sub hj)

end Tight
end

-- SECTION: TCOrient

/-! A nonzero face-sign moment forces every window to be used,
and forces the tags to map the two exposed faces to exposed faces. -/
noncomputable section
open Finset
open scoped Classical
namespace Tight
variable {r q : ℕ} {X : Type} {π : X → Pos q r} {f : Pos q r → X}
  {J : Finset (Pos q r)} {i : Pos q r}

def Orients (f : Pos q r → X) (i : Pos q r) (u : Keys π (region f i)) :=
  (u.a = f i ∧ u.b = f (rim i)) ∨ (u.a = f (rim i) ∧ u.b = f i)

theorem Shared.tip (h : Shared π f J) (hr : 2 ≤ r) (hq : 2 ≤ q)
    (hf : Function.Injective f) (hi : i ∈ J)
    {x : X} (hx : x ∈ region f i) (he : (region f i).erase x ∈ parts π (region f i)) :
    (x = f i ∧ nxt i ∈ J) ∨ (x = f (rim i) ∧ prv i ∈ J) := by
  obtain ⟨j,hj,hn,hshare⟩ := h i hi _ he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  have hsub := parts_sub hshare
  rw [region_erase hf] at hsub
  have h' : (segment i).erase v ⊆ segment j := (image_subset_image_iff hf).mp hsub
  rcases share_tip hr hq hn hv h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,hj⟩
  · exact .inr ⟨rfl,hj⟩

theorem Shared.pair (h : Shared π f J) (hr : 2 ≤ r) (hq : 2 ≤ q)
    (hf : Function.Injective f) (hi : i ∈ J) (u : Keys π (region f i)) :
    Orients f i u ∧ nxt i ∈ J := by
  have ha := h.tip hr hq hf hi u.mem_a (by rw [parts_keys hr hq u]; exact mem_insert_self _ _)
  have hb := h.tip hr hq hf hi u.mem_b (by rw [parts_keys hr hq u]; simp)
  rcases ha with ⟨ha,ha'⟩|⟨ha,ha'⟩ <;> rcases hb with ⟨hb,hb'⟩|⟨hb,hb'⟩
  · exact (u.ne hr (ha.trans hb.symm)).elim
  · exact ⟨.inl ⟨ha,hb⟩,ha'⟩
  · exact ⟨.inr ⟨ha,hb⟩,hb'⟩
  · exact (u.ne hr (ha.trans hb.symm)).elim

theorem Shared.whole (h : Shared π f J) (hr : 2 ≤ r) (hq : 2 ≤ q)
    (hf : Function.Injective f) (hn : J.Nonempty) : J = univ := by
  obtain ⟨i,hi⟩ := hn
  apply eq_univ_of_forall
  apply ring_closed (fun x => x ∈ J) _ hi
  intro j hj
  exact (h.pair hr hq hf hj (Classical.choice (h.active hr hq hf hj))).2

theorem Orients.tags {u : Keys π (region f i)} (h : Orients f i u) :
    (π (f i) = u.node ∧ π (f (rim i)) = rim u.node) ∨
    (π (f (rim i)) = u.node ∧ π (f i) = rim u.node) := by
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact .inl ⟨(congrArg π ha.symm).trans u.tag_a,(congrArg π hb.symm).trans u.tag_b⟩
  · exact .inr ⟨(congrArg π ha.symm).trans u.tag_a,(congrArg π hb.symm).trans u.tag_b⟩

theorem tag_ne_next (hr : 3 ≤ r) (hf : Function.Injective f)
    (u : ∀ i, Keys π (region f i)) (h : ∀ i, Orients f i (u i)) (i : Pos q r) :
    (u i).node ≠ (u (nxt i)).node := by
  intro he
  have h₀ : π (f (nxt i)) = (u i).node ∨ π (f (nxt i)) = rim (u i).node := by
    rw [he]
    exact (h (nxt i)).tags.imp And.left And.right
  have h₁ : f (nxt i) ∈ region f i := mem_image.mpr ⟨_,row_nxt_mem (by omega) _,rfl⟩
  have h₂ : f i ∈ region f i := mem_image.mpr ⟨_,seg_self _,rfl⟩
  have h₃ : f (rim i) ∈ region f i := mem_image.mpr ⟨_,rim_mem _,rfl⟩
  have h₄ : π (f (nxt i)) ≠ π (f i) :=
    fun e => nxt_ne (by omega) _ (hf ((u i).inj h₁ h₂ e))
  have h₅ : π (f (nxt i)) ≠ π (f (rim i)) :=
    fun e => nxt_not_rim hr _ (hf ((u i).inj h₁ h₃ e))
  rcases (h i).tags with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases h₀ with hh|hh
  · exact h₄ (hh.trans ha.symm)
  · exact h₅ (hh.trans hb.symm)
  · exact h₅ (hh.trans ha.symm)
  · exact h₄ (hh.trans hb.symm)

theorem tag_neighbour (hr : 3 ≤ r) (hq : 2 ≤ q)
    (u : ∀ i, Keys π (region f i)) {i j x : Pos q r}
    (hne : (u i).node ≠ (u j).node) (he : π (f x) = (u i).node)
    (hs : (segment i).erase x ⊆ segment j) : nxt (u i).node = (u j).node := by
  have hsub : (segment (u i).node).erase (u i).node ⊆ segment (u j).node := by
    intro y hy
    obtain ⟨hn,hm⟩ := mem_erase.mp hy
    rw [← (u i).tagged] at hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    have hzx : z ≠ x := fun e => hn (e ▸ he)
    rw [← (u j).tagged]
    exact mem_image.mpr ⟨_,mem_image.mpr ⟨z,hs (mem_erase.mpr ⟨hzx,hz⟩),rfl⟩,rfl⟩
  rcases share_tip (by omega) hq hne (seg_self _) hsub with h|h
  · exact h.2
  · exact (rim_ne (by omega) _ h.1.symm).elim

theorem tag_bijective (hr : 3 ≤ r) (hq : 2 ≤ q) (hf : Function.Injective f)
    (u : ∀ i, Keys π (region f i)) (h : ∀ i, Orients f i (u i)) :
    Function.Bijective (fun i => (u i).node) := by
  apply Finite.surjective_iff_bijective.mp
  let P := fun y => ∃ i, (u i).node = y
  have hc (y) (hy : P y) : P (nxt y) := by
    obtain ⟨i,rfl⟩ := hy
    rcases (h i).tags with hi|hi
    · exact ⟨nxt i,(tag_neighbour hr hq u (tag_ne_next hr hf u h i) hi.1 border).symm⟩
    · have hs := (tag_ne_next hr hf u h (prv i)).symm
      rw [nxt_prv] at hs
      exact ⟨prv i,(tag_neighbour hr hq u hs hi.1 border').symm⟩
  intro y
  exact ring_closed P hc (i := (u y).node) ⟨y,rfl⟩ y

end Tight
end

-- SECTION: TCSigns

/-! Binary signs: every nonempty proper sign product vanishes as soon
as some selected window uses a private subset of labels. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight
variable {U I : Type} [DecidableEq U]

def bit (b : Bool) : ℝ := if b then 1 else -1

theorem bit_sq (b : Bool) : bit b * bit b = 1 := by cases b <;> norm_num [bit]
theorem bit_neg (b : Bool) : bit (!b) = -bit b := by cases b <;> norm_num [bit]

def parity (A : Finset U) (s : U → Bool) := ∏ i ∈ A, bit (s i)

def flipAt (a : U) : (U → Bool) ≃ (U → Bool) where
  toFun s := update s a (!s a)
  invFun s := update s a (!s a)
  left_inv := by intro s; simp
  right_inv := by intro s; simp

omit [DecidableEq U] in
theorem parity_sq (A : Finset U) (s : U → Bool) : parity A s * parity A s = 1 := by
  rw [parity,← prod_mul_distrib]
  simp only [bit_sq,prod_const_one]

theorem parity_fixed {A : Finset U} {a : U} (h : a ∉ A) (s : U → Bool) :
    parity A (flipAt a s) = parity A s := by
  apply prod_congr rfl
  intro i hi
  have he : i ≠ a := fun e => h (e ▸ hi)
  simp [flipAt,he]

theorem parity_neg {A : Finset U} {a : U} (h : a ∈ A) (s : U → Bool) :
    parity A (flipAt a s) = -parity A s := by
  have ha : ∀ u : U → Bool, parity A u = bit (u a) * parity (A.erase a) u :=
    fun u => (mul_prod_erase A (fun x => bit (u x)) h).symm
  rw [ha,ha s,parity_fixed (notMem_erase _ _)]
  simp [flipAt,bit_neg]

variable [Fintype U]

theorem vanish {f : (U → Bool) → ℝ} (a : U) (h : ∀ s, f (flipAt a s) = -f s) :
    av f = 0 := by
  have he := av_equiv (flipAt a) f
  have hn : av (fun s => f (flipAt a s)) = -1 * av f := by
    rw [← mul_av]
    exact av_eq fun s => by rw [h,neg_one_mul]
  linarith

theorem vanish_one (A : Finset U) (d : ℝ) (hn : A.Nonempty) :
    av (fun s => d * parity A s) = 0 := by
  obtain ⟨a,ha⟩ := hn
  apply vanish a
  intro s
  simp only [parity_neg ha,mul_neg]

theorem vanish_prod [DecidableEq I] (A : I → Finset U) (d : I → ℝ)
    (J : Finset I) {j : I} (hj : j ∈ J) {a : U}
    (ha : a ∈ A j) (hp : ∀ i ∈ J, j ≠ i → a ∉ A i) :
    av (fun s => ∏ i ∈ J, d i * parity (A i) s) = 0 := by
  apply vanish a
  intro s
  have h (v : U → Bool) : (∏ i ∈ J, d i * parity (A i) v) =
      d j * parity (A j) v * ∏ i ∈ J.erase j, d i * parity (A i) v :=
    (mul_prod_erase J _ hj).symm
  have ht : (∏ i ∈ J.erase j, d i * parity (A i) (flipAt a s)) =
      ∏ i ∈ J.erase j, d i * parity (A i) s := by
    apply prod_congr rfl
    intro i hi
    obtain ⟨hne,hm⟩ := mem_erase.mp hi
    rw [parity_fixed (hp i hm hne.symm)]
  rw [h,h s,ht,parity_neg ha,mul_neg,neg_mul]

theorem ind_sign {v : ℝ} (h : v*v = 1) : ind (v = 1) = (1+v)*(1/2) := by
  have hh : (v-1)*(v+1) = 0 := by linarith
  rcases mul_eq_zero.mp hh with hh|hh
  · have hv : v = 1 := by linarith
    rw [ind_yes hv,hv]; norm_num
  · have hv : v ≠ 1 := by linarith
    rw [ind_no hv]; linarith

omit [DecidableEq U] in
theorem av_sum_on (S : Finset I) (f : U → I → ℝ) :
    av (fun u => ∑ i ∈ S, f u i) = ∑ i ∈ S, av (fun u => f u i) := by
  simp only [av,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

theorem prob_all [Fintype I] [Nonempty I] [DecidableEq I]
    (w : I → (U → Bool) → ℝ) (hs : ∀ i s, w i s * w i s = 1)
    (hproper : ∀ J : Finset I, J.Nonempty → J ≠ univ →
      av (fun s => ∏ i ∈ J, w i s) = 0) :
    vol (fun s => ∀ i, w i s = 1) =
      (1 + av (fun s => ∏ i, w i s)) * (1/2 : ℝ) ^ Fintype.card I := by
  have he (s : U → Bool) : ind (∀ i, w i s = 1) =
      (∑ J ∈ (univ : Finset I).powerset, ∏ i ∈ J, w i s) * (1/2 : ℝ)^Fintype.card I := by
    rw [prod_ind]
    simp only [ind_sign (hs _ _),prod_mul_distrib,prod_const,card_univ,prod_one_add]
  let f := fun J : Finset I => av (fun s => ∏ i ∈ J, w i s)
  have hsum : (∑ J ∈ (univ : Finset I).powerset, f J) = 1 + f univ := by
    rw [← add_sum_erase _ _ (empty_mem_powerset _)]
    have h₀ : f ∅ = 1 := by simp only [f,prod_empty,av_const]
    rw [h₀]
    congr 1
    apply sum_eq_single_of_mem univ
    · exact mem_erase.mpr ⟨univ_nonempty.ne_empty,mem_powerset.mpr (Subset.refl _)⟩
    · intro J hJ hn
      exact hproper J (nonempty_iff_ne_empty.mpr (mem_erase.mp hJ).1) hn
  unfold vol
  simp only [he,av_mul]
  rw [av_sum_on (univ : Finset I).powerset (fun s J => ∏ i ∈ J, w i s)]
  exact congrArg (fun a => a * (1/2 : ℝ)^Fintype.card I) hsum

end Tight
end

-- SECTION: TCMoment

noncomputable section
open Finset
open scoped Classical
namespace Tight
variable {r q : ℕ} {X : Type} {π : X → Pos q r} {f : Pos q r → X}

def value (π : X → Pos q r) (o : Pos q r) (S : Finset X) (s : Finset X → Bool) :=
  coeff π o S * parity (parts π S) s

def host (π : X → Pos q r) (o : Pos q r) (s : Finset X → Bool) (S : Finset X) :=
  value π o S s = 1

def exactTags (π : X → Pos q r) (f : Pos q r → X) := ∀ i, π (f i) = i

theorem value_sq (o : Pos q r) (S : Finset X) (s : Finset X → Bool) :
    value π o S s * value π o S s = 1 := by
  rw [value,mul_mul_mul_comm,coeff_square,parity_sq,one_mul]

def exactKeys (h : exactTags π f) (i : Pos q r) : Keys π (region f i) where
  node := i
  a := f i
  b := f (rim i)
  tagged := by
    have he : π ∘ f = id := funext h
    rw [region,image_image,he,image_id]
  inj := by
    intro a ha b hb he
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha
    obtain ⟨w,_,rfl⟩ := mem_image.mp hb
    rw [h v,h w] at he
    exact congrArg f he
  mem_a := mem_image.mpr ⟨_,seg_self _,rfl⟩
  mem_b := mem_image.mpr ⟨_,rim_mem _,rfl⟩
  tag_a := h i
  tag_b := h (rim i)

theorem parity_pair (hr : 2 ≤ r) (hq : 2 ≤ q) (hf : Function.Injective f)
    {i : Pos q r} {u : Keys π (region f i)} (hu : Orients f i u) (s : Finset X → Bool) :
    parity (parts π (region f i)) s =
      bit (s ((right i).image f)) * bit (s ((left i).image f)) := by
  have hne : (region f i).erase u.a ≠ (region f i).erase u.b :=
    fun he => u.ne hr ((erase_inj _ u.mem_a).mp he)
  rw [parts_keys hr hq u,parity,prod_insert (by simpa only [mem_singleton] using hne),prod_singleton]
  rcases hu with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha,hb,region_erase hf,region_erase hf]; rfl
  · rw [ha,hb,region_erase hf,region_erase hf,mul_comm]; rfl

theorem full_negative (hr : 3 ≤ r) (hq : 2 ≤ q) (hf : Function.Injective f)
    (u : ∀ i, Keys π (region f i)) (h : ∀ i, Orients f i (u i))
    (o : Pos q r) (s : Finset X → Bool) :
    (∏ i, value π o (region f i) s) = -1 := by
  let L := fun i : Pos q r => bit (s ((left i).image f))
  let d := fun i : Pos q r => if i = o then (-1:ℝ) else 1
  let e := Equiv.ofBijective (fun i => (u i).node) (tag_bijective hr hq hf u h)
  have hv (i : Pos q r) :
      value π o (region f i) s = d (e i) * (L (turn q r i) * L i) := by
    rw [value,coeff_keys (by omega) hq (u i),parity_pair (by omega) hq hf (h i),right_eq]
    rfl
  have hd : (∏ i, d i) = -1 := by
    rw [prod_eq_single_of_mem o (mem_univ _) (fun j _ hj => by simp [d,hj])]
    simp [d]
  have hL : (∏ i, L i) * (∏ i, L i) = 1 := by
    rw [← prod_mul_distrib]
    simp only [L,bit_sq,prod_const_one]
  simp only [hv,prod_mul_distrib,e.prod_comp d,Equiv.prod_comp (turn q r) L,hd,hL,mul_one]

variable [Fintype X]

theorem nonshared_zero (o : Pos q r) {J : Finset (Pos q r)} (h : ¬ Shared π f J) :
    av (fun s => ∏ i ∈ J, value π o (region f i) s) = 0 := by
  unfold Shared at h
  push Not at h
  obtain ⟨j,hj,D,hd,hp⟩ := h
  exact vanish_prod (fun i => parts π (region f i)) (fun i => coeff π o (region f i)) J hj hd hp

theorem proper_zero (hr : 2 ≤ r) (hq : 2 ≤ q) (hf : Function.Injective f)
    (o : Pos q r) (J : Finset (Pos q r)) (hne : J.Nonempty) (hJ : J ≠ univ) :
    av (fun s => ∏ i ∈ J, value π o (region f i) s) = 0 :=
  nonshared_zero o fun h => hJ (h.whole hr hq hf hne)

theorem full_moment (hr : 3 ≤ r) (hq : 2 ≤ q) (hf : Function.Injective f)
    (o : Pos q r) :
    av (fun s => ∏ i, value π o (region f i) s) ≤ -ind (exactTags π f) := by
  by_cases hx : exactTags π f
  · rw [ind_yes hx]
    exact av_upper fun s => (full_negative hr hq hf (exactKeys hx)
      (fun _ => .inl ⟨rfl,rfl⟩) o s).le
  rw [ind_no hx,neg_zero]
  by_cases hs : Shared π f univ
  · let u := fun i => Classical.choice (hs.active (by omega) hq hf (mem_univ i))
    have h (i) := (hs.pair (by omega) hq hf (mem_univ i) (u i)).1
    exact av_upper fun s => (full_negative hr hq hf u h o s).trans_le (by norm_num)
  · exact (nonshared_zero o hs).le

theorem probability (hr : 3 ≤ r) (hq : 2 ≤ q) (hf : Function.Injective f)
    (π : X → Pos q r) (o : Pos q r) :
    vol (fun s => ∀ i, host π o s (region f i)) ≤
    (1-ind (exactTags π f)) * (1/2 : ℝ) ^ (q*r) := by
  let _ : Nonempty (Pos q r) := ⟨o⟩
  have h := prob_all (fun i => value π o (region f i))
    (fun _ s => value_sq _ _ s) (proper_zero (by omega) hq hf o)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  refine h.trans_le (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [sub_eq_add_neg]
  exact add_le_add_right (full_moment hr hq hf o) _

theorem single_half (π : X → Pos q r) (o : Pos q r) (S : Finset X) :
    vol (fun s => host π o s S) = 1/2 := by
  have hx : av (fun s => value π o S s) = 0 :=
    vanish_one _ _ (parts_nonempty _ _)
  simp only [vol,host,ind_sign (value_sq _ _ _),av_mul,av_add,av_const,hx,add_zero,one_mul]

end Tight
end

-- SECTION: TCCollision

/-! All host measures below are over genuine unweighted edge sets. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight
variable {X V : Type} [Fintype X] [Nonempty X] [Fintype V] [DecidableEq V]

omit [Nonempty X] in
theorem vol_point (x : X) : vol (fun y => y = x) = 1 / Fintype.card X := by
  simp only [vol,av,ind,sum_ite_eq',mem_univ,ite_true]

theorem vol_same {i j : V} (hne : j ≠ i) :
    vol (fun f : V → X => f i = f j) = 1 / Fintype.card X := by
  rw [← av_deg i]
  have h (x : V → X) :
      deg i (fun f => f i = f j) x = 1 / Fintype.card X := by
    simp only [deg,update_self,update_of_ne hne,vol_point]
  exact (av_eq h).trans (av_const _)

theorem collision : vol (fun f : V → X => ¬ Injective f) ≤
    (Fintype.card V : ℝ)^2 / Fintype.card X := by
  let A := fun (p : V × V) (f : V → X) => p.2 ≠ p.1 ∧ f p.1 = f p.2
  have h₁ (p : V × V) : vol (A p) ≤ 1 / Fintype.card X := by
    by_cases hp : p.2 = p.1
    · have hz : vol (A p) = 0 := by simp [A,hp,vol,ind,av_const]
      rw [hz]
      positivity
    · exact (vol_mono (Q := fun f : V → X => f p.1 = f p.2) (fun _ h => h.2)).trans_eq
        (vol_same hp)
  have h₂ (f : V → X) (h : ¬ Injective f) : ∃ p : V × V, A p f := by
    unfold Injective at h
    push Not at h
    obtain ⟨i,j,e,hn⟩ := h
    exact ⟨(i,j),hn.symm,e⟩
  refine (vol_mono h₂).trans ((vol_union A).trans ?_)
  apply le_trans (sum_le_sum (s := univ) (fun i _ => h₁ i))
  simp only [sum_const,card_univ,Fintype.card_prod,Nat.cast_mul,nsmul_eq_mul]
  exact le_of_eq (by ring)

omit [Nonempty X] in
theorem vol_each (A : V → X → Prop) :
    vol (fun f : V → X => ∀ i, A i (f i)) = ∏ i, vol (A i) := by
  simp only [vol,av,prod_ind,← Fintype.prod_sum (fun i : V => fun x => ind (A i x)),
    Fintype.card_fun,Nat.cast_pow,prod_div_distrib,prod_const,card_univ]

theorem id_mass (V X : Type) [Fintype V] [DecidableEq V] [Fintype X] [Nonempty X] :
    vol (fun f : V → V × X => ∀ i, (f i).1 = i) =
      (1 / (Fintype.card V : ℝ)) ^ Fintype.card V := by
  have h (i : V) : vol (fun z : V × X => z.1 = i) = 1 / Fintype.card V := by
    rw [vol_prod,← vol_point i]
    unfold vol
    simp only [av_const]
  rw [vol_each (fun i (z : V × X) => z.1 = i)]
  simp only [h,prod_const,card_univ]

variable {r q : ℕ}

/-- Reshape words of letters into q successive blocks of r. -/
def grouped (q r : ℕ) (X : Type) : (Pos q r → X) ≃ (Fin q → Tuple r X) :=
  ⟨fun f i j => f (i,j),fun z p => z p.1 p.2,fun _ => rfl,fun _ => rfl⟩

omit [Fintype X] [Nonempty X] in
theorem in_window (f : Pos q r → X) (i : Pos q r) :
    window (grouped q r X f) i.1 i.2 = f ∘ row i := by
  funext a
  simp only [grouped,Equiv.coe_fn_mk,window,comp_apply,row]
  split <;> rfl

omit [Fintype X] [Nonempty X] in
theorem hom_place (H : Finset X → Prop) {f : Pos q r → X} (hf : Injective f) :
    IsHom H (grouped q r X f) ↔ ∀ i, H (region f i) := by
  have he (i : Pos q r) :
      edge r H (window (grouped q r X f) i.1 i.2) ↔ H (region f i) := by
    rw [in_window,edge,region,segment,image_image]
    exact and_iff_right (hf.comp (row_inj i))
  exact ⟨fun h i => (he i).mp (h _ _),fun h i j => (he (i,j)).mpr (h _)⟩

end Tight
end

-- SECTION: TCMeans

/-! Concentration is unnecessary: one average and Jensen exhibit a host. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Tight
variable {r q : ℕ} {X : Type} [Fintype X] [Nonempty X]

theorem mean_edge (π : X → Pos q r) (o : Pos q r) :
    (1/2:ℝ) ≤ av (fun s => vol (edge r (host π o s))) +
      (r:ℝ)^2 / Fintype.card X := by
  have h₁ : (1/2:ℝ) ≤ av (fun s => vol (edge r (host π o s))) +
      vol (fun z : Tuple r X => ¬ Injective z) := by
    unfold vol
    rw [av_comm,← av_add]
    apply av_lower
    intro z
    by_cases hz : Injective z
    · have he : (fun s => ind (edge r (host π o s) z)) =
          (fun s => ind (host π o s (univ.image z))) := by
        funext s; simp only [edge,hz,true_and]
      rw [he,ind_no (not_not.mpr hz),add_zero]
      exact (single_half _ _ _).ge
    · rw [ind_yes hz]
      have h := av_nn (fun s => ind_nn (edge r (host π o s) z))
      linarith
  apply h₁.trans
  apply add_le_add_right
  simpa only [Fintype.card_fin] using (collision (V := Fin r) (X := X))

theorem mean_hom (hr : 3 ≤ r) (hq : 2 ≤ q) (π : X → Pos q r) (o : Pos q r) :
    av (fun s => homDensity r q (host π o s)) ≤
    (1 - vol (exactTags π)) * (1/2:ℝ)^(q*r) +
      ((q*r : ℕ):ℝ)^2 / Fintype.card X := by
  have hsub (s : Finset X → Bool) :
      homDensity r q (host π o s) =
      vol (fun f : Pos q r → X => IsHom (host π o s) (grouped q r X f)) :=
    (vol_equiv (grouped q r X) (fun z => IsHom (host π o s) z)).symm
  have h (f : Pos q r → X) :
      vol (fun s => IsHom (host π o s) (grouped q r X f)) ≤
      (1-ind (exactTags π f)) * (1/2:ℝ)^(q*r) + ind (¬ Injective f) := by
    by_cases hf : Injective f
    · rw [ind_no (not_not.mpr hf),add_zero]
      exact (vol_eq fun s => hom_place (host π o s) hf).trans_le (probability hr hq hf π o)
    · rw [ind_yes hf]
      exact (vol_le _).trans (le_add_of_nonneg_left
        (mul_nonneg (sub_nonneg.mpr (ind_le _)) (by positivity)))
  have h₁ := av_le h
  rw [av_add,av_mul,av_sub,av_const] at h₁
  have h₂ : vol (fun f : Pos q r → X => ¬ Injective f) ≤
      ((q*r : ℕ):ℝ)^2 / Fintype.card X := by
    simpa only [Pos,Fintype.card_prod,Fintype.card_fin] using
      (collision (V := Pos q r) (X := X))
  simp_rw [hsub]
  unfold vol
  rw [av_comm]
  exact h₁.trans (add_le_add_right h₂ _)

theorem scaled_tags (q r : ℕ) (Y : Type) [Fintype Y] [Nonempty Y] :
    vol (exactTags (Prod.fst : Pos q r × Y → Pos q r)) =
      (1/((q*r:ℕ):ℝ))^(q*r) := by
  unfold exactTags
  simpa only [Pos,Fintype.card_prod,Fintype.card_fin]
    using id_mass (Pos q r) Y

theorem slope (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 1)
    (hb' : b ≤ 1) {e : ℝ} (he : 0 ≤ e) (h : a ≤ b + e) :
    a^n ≤ b^n + n*e := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := mul_le_mul_of_nonneg_right h (pow_nonneg ha n)
    have h₂ := mul_le_mul_of_nonneg_left ih hb
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_one₀ ha ha' (n := n)) he
    have h₄ := mul_le_of_le_one_left (by positivity : 0 ≤ (n:ℝ)*e) hb'
    rw [pow_succ',pow_succ']
    push_cast
    linarith

end Tight
end

-- SECTION: TCStrict

noncomputable section
open Finset
open scoped Classical
namespace Tight
variable {r q : ℕ} {X : Type} [Fintype X] [Nonempty X]

theorem signs_separate (hr : 3 ≤ r) (hq : 2 ≤ q)
    (π : X → Pos q r) (o : Pos q r)
    (hsize : (((q*r : ℕ):ℝ)^2 + ((q*r : ℕ):ℝ)*r^2) / Fintype.card X <
      vol (exactTags π) * (1/2:ℝ)^(q*r)) :
    ∃ s, homDensity r q (host π o s) < vol (edge r (host π o s)) ^ (q*r) := by
  let p := fun s => vol (edge r (host π o s))
  let t := fun s => homDensity r q (host π o s)
  have hp (s) : 0 ≤ p s := vol_nn _
  have hp' : av p ≤ 1 := av_upper fun _ => vol_le _
  have hm : (1/2:ℝ) ≤ av p + (r:ℝ)^2 / Fintype.card X := mean_edge π o
  have hs := slope (q*r) (by norm_num : (0:ℝ) ≤ 1/2) (av_nn hp)
    (by norm_num) hp' (by positivity) hm
  have ht : av t ≤ (1 - vol (exactTags π)) * (1/2:ℝ)^(q*r) +
      ((q*r : ℕ):ℝ)^2 / Fintype.card X := mean_hom hr hq π o
  rw [add_div,mul_div_assoc] at hsize
  have h₁ : av t < av p ^ (q*r) := by linarith
  by_contra! hfail
  exact h₁.not_ge ((pow_av _ p hp).trans (av_le hfail))

theorem positive_cycle (H : Finset X → Prop) (q : ℕ) (hp : 0 < vol (edge r H)) :
    0 < homDensity r q H := by
  obtain ⟨x,hx⟩ := vol_exists hp
  unfold homDensity
  apply vol_pos (x := fun _ => x)
  intro i j
  have he : window (fun _ : Fin q => x) i j = x := by funext a; simp [window]
  rw [he]
  exact hx

theorem large_size (m r : ℕ) (hm : 0 < m) :
    ∃ N : ℕ, 0 < N ∧ ((m:ℝ)^2 + m*r^2)/((m:ℝ)*N) <
      (1/(m:ℝ))^m * (1/2:ℝ)^m := by
  let g := (1/(m:ℝ))^m * (1/2:ℝ)^m
  have hg : 0 < g := by unfold g; positivity
  let a := (m:ℝ)^2 + m*r^2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (a/(g*m))
  have hn : 0 < (N : ℝ) := lt_trans (by positivity) hN
  refine ⟨N,by exact_mod_cast hn,?_⟩
  have h := (div_lt_iff₀ (by positivity)).mp hN
  apply (div_lt_iff₀ (by positivity)).mpr
  change a < g * ((m:ℝ)*N)
  exact h.trans_eq (by ring)

/-- A finite simple host witnessing strict failure, for every partite length
and every uniformity at least three, including even uniformities. -/
theorem strict_host (hr : 3 ≤ r) (hq : 2 ≤ q) :
    ∃ N : ℕ, 0 < N ∧ ∃ H : Finset (Pos q r × Fin N) → Prop,
      0 < homDensity r q H ∧ homDensity r q H < vol (edge r H)^(r*q) := by
  obtain ⟨N,hN,hs⟩ := large_size (q*r) r (by positivity)
  let o : Pos q r := (⟨0,by omega⟩,⟨0,by omega⟩)
  let _ : Nonempty (Pos q r) := ⟨o⟩
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let π := (Prod.fst : Pos q r × Fin N → Pos q r)
  have hl : (((q*r : ℕ):ℝ)^2 + ((q*r : ℕ):ℝ)*r^2) / Fintype.card (Pos q r × Fin N) <
      vol (exactTags π) * (1/2:ℝ)^(q*r) := by
    unfold π
    rw [scaled_tags]
    simpa only [Pos,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using hs
  obtain ⟨s,he⟩ := signs_separate hr hq π o hl
  rw [Nat.mul_comm q r] at he
  refine ⟨N,hN,host π o s,positive_cycle _ _ ?_,he⟩
  rcases (vol_nn (edge r (host π o s))).eq_or_lt with h|h
  · rw [← h,zero_pow (by positivity : r*q ≠ 0)] at he
    exact (he.not_ge (vol_nn _)).elim
  · exact h

#print axioms strict_host
end Tight
end

-- SECTION: TCLimit

/-! Matching lower half, including strict failure of the exact
Sidorenko bound and the limit in Hyunwoo Lee's Conjecture 6.1. -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Tight
variable {r q : ℕ} {X : Type} [Fintype X] [Nonempty X]

theorem box_cycle (E : Tuple r X → Prop) (hq : 0 < q) :
    vol E ^ (q^r) ≤ vol (fun z : Fin q → Tuple r X => valid E z) := by
  have h := box_all (⟨0,hq⟩ : Fin q) E
  rw [Fintype.card_fin,Fintype.card_fin] at h
  apply le_trans h
  apply le_trans _ (vol_equiv flipEquiv (fun z : Fin q → Tuple r X => valid E z)).le
  apply vol_mono
  intro z hz i t _
  have hs : cut (direct r) t (flipEquiv z i) (flipEquiv z (cycSucc i)) =
      fun a => z a (if a.val < t then cycSucc i else i) := by
    funext a
    simp only [cut,direct,Equiv.refl_symm,Equiv.refl_apply,flipEquiv,Equiv.coe_fn_mk]
    by_cases hlt : a.val < t <;> simp [hlt]
  rw [hs]
  exact hz (fun a => if a.val < t then cycSucc i else i)

theorem exponent_bounded (hr : 2 ≤ r) (hq : 0 < q) :
    BddAbove {s : ℝ | Attained r q s} := by
  refine ⟨((q^r : ℕ) : ℝ),?_⟩
  intro s hs
  obtain ⟨_,Y,fy,ny,H,ht,he⟩ := hs
  by_contra! ha
  have hp : 0 < vol (edge r H) := by
    rcases (vol_nn (edge r H)).eq_or_lt with h|h
    · have hs' := (Nat.cast_nonneg _).trans_lt ha
      rw [he,← h,Real.zero_rpow hs'.ne'] at ht
      exact (lt_irrefl _ ht).elim
    · exact h
  have hx := Real.rpow_lt_rpow_of_exponent_gt hp (edge_lt_one H hr) ha
  rw [← he,Real.rpow_natCast,hom_valid H (by omega)] at hx
  exact hx.not_ge (box_cycle _ hq)

theorem strict_sidExp (hr : 3 ≤ r) (hq : 2 ≤ q) :
    (r:ℝ)*q < sidExp r q := by
  obtain ⟨N,hN,H,ht,he⟩ := strict_host hr hq
  let _ : Nonempty (Pos q r) := ⟨(⟨0,by omega⟩,⟨0,by omega⟩)⟩
  let _ : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have hp : 0 < vol (edge r H) := by
    rcases (vol_nn (edge r H)).eq_or_lt with h|h
    · rw [← h,zero_pow (by positivity : r*q ≠ 0)] at he
      exact (he.not_ge ht.le).elim
    · exact h
  let s := Real.log (homDensity r q H) / Real.log (vol (edge r H))
  have hl := Real.log_neg hp (edge_lt_one H (by omega))
  have hs : (r:ℝ)*q < s := by
    apply (lt_div_iff_of_neg hl).mpr
    have hh := Real.log_lt_log ht he
    rwa [Real.log_pow,Nat.cast_mul] at hh
  have ha : Attained r q s := by
    refine ⟨(by positivity : (0:ℝ) ≤ r*q).trans hs.le,
      Pos q r × Fin N,inferInstance,inferInstance,H,ht,?_⟩
    rw [Real.rpow_def_of_pos hp,mul_comm]
    unfold s
    rw [div_mul_cancel₀ _ hl.ne,Real.exp_log ht]
  exact hs.trans_le (le_csSup (exponent_bounded (by omega) (by omega))
    (show s ∈ {u : ℝ | Attained r q u} from ha))

theorem tight_limit (hr : 3 ≤ r) :
    Tendsto (fun q : ℕ => sidExp r q / q) atTop (𝓝 (r:ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨L,hL⟩ := sidExp_eps r (by omega) (half_pos he)
  apply eventually_atTop.mpr
  refine ⟨L+2,?_⟩
  intro q hq
  have hqc : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hl := (lt_div_iff₀ hqc).mpr (strict_sidExp hr (by omega : 2 ≤ q))
  have hu := (div_le_iff₀ hqc).mpr (hL q (by omega))
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hl)]
  linarith

/-- Lee, On Sidorenko exponents of hypergraphs, arXiv:2509.08680v2,
Conjecture 6.1: s(C_{3q}^{(3)})=(3+o(1))q. -/
theorem lee_conjecture_6_1 :
    Tendsto (fun q : ℕ => sidExp 3 q / q) atTop (𝓝 (3:ℝ)) := by
  simpa using tight_limit (r := 3) le_rfl

#print axioms strict_sidExp
#print axioms tight_limit
#print axioms lee_conjecture_6_1
end Tight
end
