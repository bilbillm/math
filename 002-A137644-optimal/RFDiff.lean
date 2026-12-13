import RecurrenceODE
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Rational functions and their Euler vector fields
All differentiation below is formal. In particular no choice of analytic
branch, convergence neighbourhood or behaviour at infinity is assumed.
-/

noncomputable section
namespace LongJump.RF
open Polynomial IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

abbrev V := RatFunc ℂ
abbrev t : V := RatFunc.X
abbrev poly := algebraMap ℂ[X] V
abbrev cc := algebraMap ℂ V

@[simp] lemma polyX : poly X = t := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap,aeval_X]
@[simp] lemma polyC (a : ℂ) : poly (C a) = cc a := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap,aeval_C]

lemma polyNZ {p : ℂ[X]} (hp : p ≠ 0) : poly p ≠ 0 := RatFunc.algebraMap_ne_zero hp

private def diff0 (g : V) : V :=
  (poly (derivative g.num) * poly g.denom - poly g.num * poly (derivative g.denom))
    / (poly g.denom)^2

private lemma diff0_frac (p q : ℂ[X]) (h : q ≠ 0) :
    diff0 (poly p / poly q) =
      (poly (derivative p)*poly q-poly p*poly (derivative q))/(poly q)^2 := by
  let g := poly p / poly q
  have e : g.num*q = p*g.denom := (RatFunc.num_mul_eq_mul_denom_iff h).mpr rfl
  have e0 := congrArg poly e
  have e1 := congrArg poly (congrArg derivative e)
  simp only [derivative_mul, map_add, map_mul] at e0 e1
  have h1 := polyNZ h
  have h2 := polyNZ g.denom_ne_zero
  change (poly (derivative g.num) * poly g.denom - poly g.num * poly (derivative g.denom))
    / (poly g.denom)^2 = _
  field_simp
  linear_combination poly g.denom * poly q * e1 -
    (poly q * poly (derivative g.denom) + poly g.denom * poly (derivative q)) * e0

private lemma diff0_poly (p : ℂ[X]) : diff0 (poly p) = poly (derivative p) := by
  simpa using diff0_frac p 1 one_ne_zero

private lemma diff0_add (f g : V) : diff0 (f+g) = diff0 f + diff0 g := by
  induction f using RatFunc.induction_on with
  | f a b hb =>
    induction g using RatFunc.induction_on with
    | f p q hq =>
      have he : poly a / poly b + poly p / poly q = poly (a*q+p*b) / poly (b*q) := by
        rw [map_mul,map_add,map_mul,map_mul]
        field_simp [polyNZ hb,polyNZ hq]
      rw [he,diff0_frac _ _ (mul_ne_zero hb hq),diff0_frac _ _ hb,diff0_frac _ _ hq]
      simp only [map_add,map_mul,derivative_mul]
      field_simp [polyNZ hb,polyNZ hq]
      ring

private lemma diff0_mul (f g : V) : diff0 (f*g) = f * diff0 g + g * diff0 f := by
  induction f using RatFunc.induction_on with
  | f a b hb =>
    induction g using RatFunc.induction_on with
    | f p q hq =>
      have he : poly a / poly b * (poly p / poly q) = poly (a*p) / poly (b*q) := by
        rw [div_mul_div_comm,map_mul,map_mul]
      rw [he,diff0_frac _ _ (mul_ne_zero hb hq),diff0_frac _ _ hb,diff0_frac _ _ hq]
      simp only [map_add,map_mul,derivative_mul]
      field_simp [polyNZ hb,polyNZ hq]
      ring

def diff : Derivation ℂ V V where
  toFun := diff0
  map_add' := diff0_add
  map_smul' a f := by
    change diff0 (a • f) = a • diff0 f
    simp only [Algebra.smul_def,← polyC,diff0_mul,diff0_poly,derivative_C,map_zero,
      mul_zero,add_zero]
  map_one_eq_zero' := by
    change diff0 1 = 0
    simpa using diff0_poly 1
  leibniz' := diff0_mul

@[simp] lemma dpoly (p : ℂ[X]) : diff (poly p) = poly (derivative p) := diff0_poly p

@[simp] lemma dt : diff t = 1 := by simpa using dpoly X

def E (x : V) : Derivation ℂ V V := (x/diff x) • diff

lemma E_apply (x g : V) : E x g = x/diff x * diff g := rfl
lemma E_self {x : V} (hx : diff x ≠ 0) : E x x = x := div_mul_cancel₀ x hx

lemma transc {x : V} (hx : diff x ≠ 0) : Transcendental ℂ x := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨a,rfl⟩
  exact hx (diff.map_algebraMap a)

lemma d_base {x : V} {δ : Derivation ℂ V V} (hδ : δ x ∈ ℂ⟮x⟯)
    {u : V} (hu : u ∈ ℂ⟮x⟯) : δ u ∈ ℂ⟮x⟯ := by
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff ℂ _).mp hu
  have h (b : ℂ[X]) : aeval x b ∈ ℂ⟮x⟯ := (mem_adjoin_simple_iff ℂ _).mpr
    ⟨b,1,by simp⟩
  simp only [Derivation.leibniz_div, Derivation.map_aeval,smul_eq_mul]
  exact mul_mem (pow_mem (inv_mem (h q)) _) (sub_mem
    (mul_mem (h q) (mul_mem (h _) hδ)) (mul_mem (h p) (mul_mem (h _) hδ)))

#print axioms diff
#print axioms d_base
end LongJump.RF
