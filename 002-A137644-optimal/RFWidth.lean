import RFDegree

/-!
# Recurrence width bounds the number of independent Euler strings

No analytic continuation. After quotienting by the polynomials in x,
clear denominators in the Euler operator. A recurrence of width r leaves
at most r generators over the polynomial ring in that operator.
-/
noncomputable section
namespace LongJump.RF
open Polynomial IntermediateField Module
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def mix (x f : V) {r : ℕ} (a : Fin r → ℂ[X]) :=
  ∑ i : Fin r, op x (a i) (x^i.val*f)

def Gen (x f : V) (r : ℕ) (g : V) : Prop :=
  ∃ (p : ℂ[X]) (a : Fin r → ℂ[X]), p ≠ 0 ∧ op x p g - mix x f a ∈ Reg x

variable {x f g z : V} {r h : ℕ}

lemma mix_op (x f : V) (p : ℂ[X]) (a : Fin r → ℂ[X]) :
    op x p (mix x f a) = mix x f (p • a) := by
  simp only [mix,map_sum,Pi.smul_apply,smul_eq_mul,op_mul]

lemma mix_add (x f : V) (a b : Fin r → ℂ[X]) :
    mix x f (a+b) = mix x f a + mix x f b := by
  simp only [mix,Pi.add_apply,op_add,Finset.sum_add_distrib]

lemma mix_zero (x f : V) (r : ℕ) : mix x f (0 : Fin r → ℂ[X]) = 0 := by
  simp [mix]

lemma mix_sum {ι : Type} (x f : V) (s : Finset ι) (a : ι → Fin r → ℂ[X]) :
    mix x f (∑ i ∈ s, a i) = ∑ i ∈ s, mix x f (a i) := by
  simp only [mix,Finset.sum_apply,map_sum,LinearMap.sum_apply]
  rw [Finset.sum_comm]

namespace Gen

lemma of_reg (f : V) (r : ℕ) (h : g ∈ Reg x) : Gen x f r g := by
  refine ⟨1,0,one_ne_zero,?_⟩
  rwa [mix_zero,map_one,one_apply_eq_self,sub_zero]

lemma add (hx : diff x ≠ 0) (hg : Gen x f r g) (hz : Gen x f r z) :
    Gen x f r (g+z) := by
  obtain ⟨p,a,hp,he⟩ := hg
  obtain ⟨q,b,hq,ht⟩ := hz
  refine ⟨p*q,q • a + p • b,mul_ne_zero hp hq,?_⟩
  rw [map_add,mix_add,← mix_op,← mix_op,op_mul,op_mul,op_comm x g p q]
  have e := Submodule.add_mem (Reg x) (reg_op hx q he) (reg_op hx p ht)
  rw [map_sub,map_sub,sub_add_sub_comm] at e
  exact e

lemma sub (hx : diff x ≠ 0) (hg : Gen x f r g) (hz : Gen x f r z) :
    Gen x f r (g-z) := by
  obtain ⟨p,a,hp,he⟩ := hg
  obtain ⟨q,b,hq,ht⟩ := hz
  refine ⟨p*q,q • a - p • b,mul_ne_zero hp hq,?_⟩
  have hm : mix x f (q • a - p • b) = op x q (mix x f a) - op x p (mix x f b) := by
    rw [mix_op,mix_op,eq_sub_iff_add_eq,← mix_add,sub_add_cancel]
  rw [map_sub,hm,op_mul,op_mul,op_comm x g p q]
  have e := Submodule.sub_mem (Reg x) (reg_op hx q he) (reg_op hx p ht)
  rw [map_sub,map_sub,sub_sub_sub_comm] at e
  exact e

lemma sum {ι : Type} {s : Finset ι} {a : ι → V} (hx : diff x ≠ 0)
    (hg : ∀ i ∈ s, Gen x f r (a i)) : Gen x f r (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact of_reg _ _ (Submodule.zero_mem _)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add hx (hg _ (Finset.mem_insert_self _ _))
      (ih (fun j hj => hg _ (Finset.mem_insert_of_mem hj)))

lemma apply_op (hx : diff x ≠ 0) (q : ℂ[X]) (hg : Gen x f r g) :
    Gen x f r (op x q g) := by
  obtain ⟨p,a,hp,he⟩ := hg
  refine ⟨p,q • a,hp,?_⟩
  rw [op_comm x g p q,← mix_op,← map_sub]
  exact reg_op hx q he

lemma clear {p : ℂ[X]} (hp : p ≠ 0) (hg : Gen x f r (op x p g)) :
    Gen x f r g := by
  obtain ⟨q,a,hq,he⟩ := hg
  exact ⟨q*p,a,mul_ne_zero hq hp,by rw [op_mul];exact he⟩

lemma simple (x f : V) {i : ℕ} (hi : i < r) : Gen x f r (x^i*f) := by
  let j : Fin r := ⟨i,hi⟩
  refine ⟨1,fun k => if k=j then 1 else 0,one_ne_zero,?_⟩
  have hm : mix x f (fun k => if k=j then 1 else 0) = x^i*f := by
    unfold mix
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro a _ hh; simp [hh]
    · simp
  rw [hm,map_one,one_apply_eq_self,sub_self]
  exact Submodule.zero_mem _

lemma endpoint (hx : diff x ≠ 0) (he : Eqn x f r h) : Gen x f r (x^r*f) := by
  obtain ⟨p,hp,_,hp'⟩ := he
  rw [Finset.sum_range_succ] at hp'
  have h1 := of_reg f r hp'
  have h2 : Gen x f r (∑ i ∈ Finset.range r, op x (p i) (x^i*f)) :=
    sum hx (fun i hi => apply_op hx _ (simple x f (Finset.mem_range.mp hi)))
  have ht := sub hx h1 h2
  rw [add_sub_cancel_left] at ht
  exact clear hp ht

lemma upto (hx : diff x ≠ 0) (he : Eqn x f r h) {i : ℕ} (hi : i ≤ r) :
    Gen x f r (x^i*f) := by
  rcases lt_or_eq_of_le hi with hi|rfl
  · exact simple _ _ hi
  exact endpoint hx he

lemma times_x (hx : diff x ≠ 0) (he : Eqn x f r h) (hg : Gen x f r g) :
    Gen x f r (x*g) := by
  obtain ⟨p,a,hp,ht⟩ := hg
  have hx' : x ∈ Reg x := reg_iff.mpr ⟨X,aeval_X _⟩
  have h1 := of_reg f r (reg_mul hx' ht)
  rw [mul_sub] at h1
  have h2 : Gen x f r (x*mix x f a) := by
    rw [mix,Finset.mul_sum]
    apply sum hx
    intro i _
    rw [op_move_back hx,← mul_assoc,← pow_succ']
    exact apply_op hx _ (upto hx he i.isLt)
  have h3 := add hx h1 h2
  rw [sub_add_cancel,op_move_back hx] at h3
  exact clear (shift_ne hp 1) h3

lemma times_poly (hx : diff x ≠ 0) (he : Eqn x f r h) (p : ℂ[X])
    (hg : Gen x f r g) : Gen x f r (aeval x p*g) := by
  have hpow (n : ℕ) : Gen x f r (x^n*g) := by
    induction n with
    | zero => simpa using hg
    | succ n ih => rw [pow_succ',mul_assoc];exact times_x hx he ih
  rw [p.as_sum_support_C_mul_X_pow,map_sum,Finset.sum_mul]
  apply sum hx
  intro i _
  rw [map_mul,aeval_C,map_pow,aeval_X,mul_assoc,← op_C]
  exact apply_op hx _ (hpow i)

lemma source (hx : diff x ≠ 0) (he : Eqn x f r h) : Gen x f r f := by
  simpa using upto hx he (Nat.zero_le r)

lemma lift (hx : diff x ≠ 0) (he : Eqn x f r h) (hg : g ∈ U x f) :
    ∃ p : ℂ[X], p ≠ 0 ∧ Gen x f r (aeval x p * g) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    refine ⟨1,one_ne_zero,?_⟩
    rw [map_one,one_mul]
    rcases hg with rfl|⟨i,rfl⟩
    · exact of_reg _ _ (reg_iff.mpr ⟨1,map_one _⟩)
    · simpa only [op_pow] using apply_op hx (X^i) (source hx he)
  | zero => exact ⟨1,one_ne_zero,by rw [mul_zero];exact of_reg _ _ (Submodule.zero_mem _)⟩
  | add g z _ _ ig iz =>
    obtain ⟨p,hp,hg⟩ := ig
    obtain ⟨q,hq,hz⟩ := iz
    refine ⟨p*q,mul_ne_zero hp hq,?_⟩
    rw [map_mul,mul_add,mul_assoc,mul_assoc,mul_left_comm (aeval x p) (aeval x q) g]
    exact add hx (times_poly hx he q hg) (times_poly hx he p hz)
  | smul a g _ ig =>
    obtain ⟨p,hp,hg⟩ := ig
    rw [IntermediateField.smul_def,smul_eq_mul]
    obtain ⟨s,b,hb⟩ := (mem_adjoin_simple_iff ℂ _).mp a.property
    rw [hb]
    by_cases h0 : aeval x b = 0
    · exact ⟨1,one_ne_zero,by simp only [h0,div_zero,zero_mul,mul_zero]
                              exact of_reg _ _ (Submodule.zero_mem _)⟩
    have hb' : b ≠ 0 := by intro h; rw [h,map_zero] at h0;exact h0 rfl
    refine ⟨b*p,mul_ne_zero hb' hp,?_⟩
    rw [map_mul,show (aeval x b * aeval x p)*(aeval x s/aeval x b*g) =
      aeval x s*(aeval x p*g) by field_simp]
    exact times_poly hx he s hg
end Gen

variable {ι : Type} [Fintype ι]

def FreeStrings (x : V) (v : ι → V) : Prop := ∀ c : ι → ℂ[X],
    (∑ i, op x (c i) (v i)) ∈ Reg x → ∀ i, c i = 0

theorem width_of_free (hx : diff x ≠ 0) (v : ι → V) (hg : ∀ i, Gen x f r (v i))
    (hfree : FreeStrings x v) : Fintype.card ι ≤ r := by
  choose p a hp he using hg
  have hi : LinearIndependent ℂ[X] a := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have e := Submodule.sum_mem (Reg x) (t:=Finset.univ)
      (fun i _ => reg_op hx (c i) (he i))
    simp only [map_sub,← op_mul,mix_op,Finset.sum_sub_distrib,← mix_sum,hc,mix_zero,
      sub_zero] at e
    intro i
    exact (mul_eq_zero.mp (hfree (fun j => c j * p j) e i)).resolve_right (hp i)
  simpa using hi.fintype_card_le_finrank

def col (x f : V) (b : ℂ[X]) : Option V → V
  | none => f
  | some g => aeval x b*g

theorem width_of_cyclic (hx : diff x ≠ 0) (hu : U x f=⊤) (he : Eqn x f r h)
    (v : ι → Option V) (hfree : ∀ b : ℂ[X], b ≠ 0 → FreeStrings x (col x f b ∘ v)) :
    Fintype.card ι ≤ r := by
  have hh : ∀ i, ∃ p : ℂ[X], p ≠ 0 ∧ ∀ b : ℂ[X], Gen x f r (col x f (b*p) (v i)) := by
    intro i
    cases v i with
    | none => exact ⟨1,one_ne_zero,fun _ => Gen.source hx he⟩
    | some g =>
      obtain ⟨p,hp,hg⟩ := Gen.lift hx he (show g ∈ U x f by rw [hu];trivial)
      refine ⟨p,hp,fun b => ?_⟩
      rw [col,map_mul,mul_assoc]
      exact Gen.times_poly hx he b hg
  choose p hp hv using hh
  let b := ∏ i, p i
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  refine width_of_free (f:=f) hx _ ?_ (hfree b hb)
  intro i
  obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  change Gen x f r (col x f (∏ i, p i) (v i))
  rw [hc,mul_comm]
  exact hv i c

#print axioms width_of_cyclic
end LongJump.RF
