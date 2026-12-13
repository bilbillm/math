import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ComputeDegree
import Fischer

/-! Minimal recurrence order of OEIS A137644 over rational coefficients.
No maximum degree is imposed, and the recurrence need only hold eventually.
The auxiliary comparisons use polynomial identities rather than analytic limits.
-/
noncomputable section
namespace A137644Minimal
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

/-- The leading terms in the polynomial variable n of the jOEIS relation have
characteristic polynomial 70 (5 z³ − 36 z² + 4 z − 4).
It has no rational root: modulo three it is constant and nonzero on affine
points, and at infinity its leading coefficient is also nonzero. -/
theorem no_rat_root (z : ℚ) :
    5*z^3 - 36*z^2 + 4*z - 4 ≠ 0 := by
  intro hz
  have h : 5*z.num^3 - 36*z.num^2*(z.den:ℤ) + 4*z.num*(z.den:ℤ)^2 -
      4*(z.den:ℤ)^3 = 0 := by
    have hd : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_ne_zero
    have e : (5:ℚ)*(z.num:ℚ)^3 - 36*(z.num:ℚ)^2*(z.den:ℚ) +
        4*(z.num:ℚ)*(z.den:ℚ)^2 - 4*(z.den:ℚ)^3 = 0 := by
      rw [← Rat.num_div_den z] at hz
      field_simp at hz
      linear_combination hz
    exact_mod_cast e
  have m : 5*(z.num : ZMod 3)^3 - 36*(z.num : ZMod 3)^2*(z.den : ZMod 3)
      + 4*(z.num : ZMod 3)*(z.den : ZMod 3)^2 - 4*(z.den : ZMod 3)^3 = 0 := by
    have e := congrArg (fun a : ℤ => (a : ZMod 3)) h
    simpa using e
  have test : ∀ a b : ZMod 3, 5*a^3-36*a^2*b+4*a*b^2-4*b^3 = 0 →
      a=0 ∧ b=0 := by decide
  obtain ⟨ha,hb⟩ := test _ _ m
  have aa : (3 : ℤ) ∣ z.num := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  have a : 3 ∣ z.num.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr aa
  have b : 3 ∣ z.den := (ZMod.natCast_eq_zero_iff _ _).mp hb
  have bad : 3 ∣ 1 := by
    rw [← z.reduced.gcd_eq_one]
    exact Nat.dvd_gcd a b
  exact (by decide : ¬ 3 ∣ (1:ℕ)) bad

theorem no_symbol (u v : ℚ)
    (h : -280*v^3 - 280*u*v^2 + (-2520)*u^2*v - 350*u^3 = 0) :
    u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · subst v
    simp at h
    exact ⟨h,rfl⟩
  have he := no_rat_root (-u/v)
  exfalso
  apply he
  field_simp
  linear_combination h / 70

/-- A polynomial and its coefficient at a possibly padded top degree. -/
structure Top (p : ℚ[X]) (d : ℕ) (a : ℚ) : Prop where
  le : p.natDegree ≤ d
  eq : p.coeff d = a

namespace Top

variable {p q : ℚ[X]} {i j : ℕ} {a b : ℚ}

theorem mul (hp : Top p i a) (hq : Top q j b) : Top (p*q) (i+j) (a*b) := by
  constructor
  · exact natDegree_mul_le.trans (Nat.add_le_add hp.le hq.le)
  · rw [coeff_mul_add_eq_of_natDegree_le hp.le hq.le, hp.eq, hq.eq]

theorem changeDeg (hp : Top p i a) (hj : i = j) : Top p j a := hj ▸ hp

theorem lead (hp : Top p i a) (hz : p = 0) : a = 0 := by
  rw [← hp.eq,hz,coeff_zero]

theorem sub (hp : Top p i a) (hq : Top q i b) : Top (p-q) i (a-b) := by
  exact ⟨natDegree_sub_le _ _ |>.trans (max_le hp.le hq.le), by rw [coeff_sub,hp.eq,hq.eq]⟩

theorem add (hp : Top p i a) (hq : Top q i b) : Top (p+q) i (a+b) := by
  exact ⟨natDegree_add_le _ _ |>.trans (max_le hp.le hq.le), by rw [coeff_add,hp.eq,hq.eq]⟩

end Top

def τ (p : ℚ[X]) := p.comp (X + C 1)

@[simp] theorem eval_τ (p : ℚ[X]) (x : ℚ) :
    (τ p).eval x = p.eval (x+1) := by simp [τ, eval_comp]

theorem Top.sh {p : ℚ[X]} {d : ℕ} {a : ℚ} (hp : Top p d a) :
    Top (τ p) d a := by
  have hd : (τ p).natDegree = p.natDegree := by
    rw [τ,natDegree_comp,natDegree_X_add_C,mul_one]
  refine ⟨hd ▸ hp.le, ?_⟩
  rcases hp.le.eq_or_lt with h|h
  · rw [← h, ← hd, coeff_natDegree,τ,leadingCoeff_comp
      (by simp [natDegree_X_add_C] : (X + C (1:ℚ)).natDegree ≠ 0)]
    rw [leadingCoeff_X_add_C, one_pow, mul_one, ← coeff_natDegree, h, hp.eq]
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt h), ← hp.eq,
      coeff_eq_zero_of_natDegree_lt h]

theorem padded (p q : ℚ[X]) (hp : p ≠ 0) :
    ∃ (d : ℕ) (u v : ℚ), Top p d u ∧ Top q d v ∧ (u ≠ 0 ∨ v ≠ 0) := by
  let d := max p.natDegree q.natDegree
  refine ⟨d,p.coeff d,q.coeff d,⟨le_max_left _ _,rfl⟩,⟨le_max_right _ _,rfl⟩,?_⟩
  by_cases h : q.natDegree ≤ p.natDegree
  · left
    simp [d, max_eq_left h, coeff_natDegree, hp]
  · right
    have hq : q ≠ 0 := by intro e; simp [e] at h
    simp [d, max_eq_right (le_of_not_ge h), coeff_natDegree, hq]

def A : ℚ[X] := -2*(X+1)*(2*X+3)*(70*X+167)
def B : ℚ[X] := 4*(X+2)*(70*X^2+237*X+203)
def Cc : ℚ[X] := -24*(X+2)*(105*X^2+408*X+365)
def D : ℚ[X] := 5*(X+2)*(X+3)*(70*X+97)

theorem tA : Top A 3 (-280) := by
  have e : A = C (-280:ℚ)*X^3+C (-1368:ℚ)*X^2+C (-2090:ℚ)*X+C (-1002:ℚ) := by
    unfold A; simp only [map_neg,map_ofNat]; ring
  rw [e]; constructor
  · compute_degree!
  · simp [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

theorem tB : Top B 3 280 := by
  have e : B = C (280:ℚ)*X^3+C (1508:ℚ)*X^2+C (2708:ℚ)*X+C (1624:ℚ) := by
    unfold B; simp only [map_neg,map_ofNat]; ring
  rw [e]; constructor
  · compute_degree!
  · simp [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

theorem tC : Top Cc 3 (-2520) := by
  have e : Cc = C (-2520:ℚ)*X^3+C (-14832:ℚ)*X^2+C (-28344:ℚ)*X+C (-17520:ℚ) := by
    unfold Cc; simp only [map_neg,map_ofNat]; ring
  rw [e]; constructor
  · compute_degree!
  · simp [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

theorem tD : Top D 3 350 := by
  have e : D = C (350:ℚ)*X^3+C (2235:ℚ)*X^2+C (4525:ℚ)*X+C (2910:ℚ) := by
    unfold D; simp only [map_neg,map_ofNat]; ring
  rw [e]; constructor
  · compute_degree!
  · simp [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

/-- A putative two-term relation and the known four-term relation cannot
both hold. Elimination gives an impossible leading symbol. -/
theorem first_obstruction (u v : ℚ[X]) (hu : u ≠ 0)
    (e : A*v*τ v*τ (τ v) - B*u*τ v*τ (τ v) + Cc*u*τ u*τ (τ v) -
      D*u*τ u*τ (τ u) = 0) : False := by
  obtain ⟨k,s,t,hs,ht,hz⟩ := padded u v hu
  have H := (((((tA.mul ht).mul ht.sh).mul ht.sh.sh).sub
    (((tB.mul hs).mul ht.sh).mul ht.sh.sh)).add
    (((tC.mul hs).mul hs.sh).mul ht.sh.sh)).sub
    (((tD.mul hs).mul hs.sh).mul hs.sh.sh)
  have z := H.lead e
  have st := no_symbol s t (by linear_combination z)
  exact hz.elim (fun h => h st.1) (fun h => h st.2)

/-- The eliminated scalar identity for a second-order relation would have
the very same forbidden characteristic root. -/
theorem second_obstruction (u v w : ℚ[X]) (hu : u ≠ 0)
    (e : u*τ w*B - A*τ w*v - D*u*τ u = 0)
    (f : u*τ w*Cc - A*τ w*w - D*u*τ v = 0) : False := by
  have e' := congrArg τ e
  simp only [τ,sub_comp,mul_comp,zero_comp] at e'
  have z : u*τ w*Cc*τ A*τ (τ w) - A*τ w*w*τ A*τ (τ w) -
      D*u*τ u*τ (τ w)*τ B + D*u*τ D*τ u*τ (τ u) = 0 := by
    unfold τ at *
    linear_combination A.comp (X+C 1) * (w.comp (X+C 1)).comp (X+C 1) * f -
      D*u*e'
  obtain ⟨k,s,t,hs,ht,hz⟩ := padded u w hu
  have h₁ := (((hs.mul ht.sh).mul tC).mul tA.sh).mul ht.sh.sh
  have h₂ := ((((tA.mul ht.sh).mul ht).mul tA.sh).mul ht.sh.sh).changeDeg
    (show 3+k+k+3+k = k+k+3+3+k by omega)
  have h₃ := ((((tD.mul hs).mul hs.sh).mul ht.sh.sh).mul tB.sh).changeDeg
    (show 3+k+k+k+3 = k+k+3+3+k by omega)
  have h₄ := ((((tD.mul hs).mul tD.sh).mul hs.sh).mul hs.sh.sh).changeDeg
    (show 3+k+3+k+k = k+k+3+3+k by omega)
  have hh := (((h₁.sub h₂).sub h₃).add h₄).lead z
  have ht' := no_symbol (-280*t) (350*s) (by linear_combination (-280*350)*hh)
  have ht0 : t = 0 := by simpa using ht'.1
  have hs0 : s = 0 := by simpa using ht'.2
  exact hz.elim (fun h => h hs0) (fun h => h ht0)

def aQ (n : ℕ) : ℚ := A137644.a n

theorem pos (n : ℕ) : 0 < aQ n := by
  have allc (m k : ℕ) : 0 ≤ A137644.choose m k := by
    induction m generalizing k with
    | zero => cases k <;> simp [A137644.choose]
    | succ m ih =>
      cases k with
      | zero => simp [A137644.choose]
      | succ k => rw [A137644.choose]; exact add_nonneg (ih k) (ih _)
  have h (k : ℕ) : 0 < A137644.total
      (fun i => A137644.choose (n+i) i * A137644.choose (n+i) (n-i)) (k+1) := by
    induction k with
    | zero => simp [A137644.total, A137644.choose_zero, A137644.choose_self]
    | succ k ih =>
      rw [A137644.total]
      exact add_pos_of_pos_of_nonneg ih (mul_nonneg (allc _ _) (allc _ _))
  unfold aQ A137644.a
  exact_mod_cast h n

theorem qJ (n : ℕ) : A.eval (n:ℚ)*aQ n + B.eval (n:ℚ)*aQ (n+1) +
    Cc.eval (n:ℚ)*aQ (n+2) + D.eval (n:ℚ)*aQ (n+3) = 0 := by
  have h := A137644.fischer (n+3) (by omega)
  unfold A137644.J at h
  simp only [Nat.add_sub_cancel, show n+3-2=n+1 by omega,
    show n+3-1=n+2 by omega] at h
  have e := congrArg (fun z : ℤ => (z:ℚ)) h
  push_cast at e
  simp only [A,B,Cc,D,eval_add,eval_mul,eval_neg,eval_X,eval_ofNat,eval_one,
    eval_pow,aQ]
  linear_combination e

def One (u v : ℚ[X]) := ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    u.eval (n:ℚ)*aQ n + v.eval (n:ℚ)*aQ (n+1) = 0

def Two (u v w : ℚ[X]) := ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    u.eval (n:ℚ)*aQ n + v.eval (n:ℚ)*aQ (n+1) + w.eval (n:ℚ)*aQ (n+2) = 0

theorem zero_tail (p : ℚ[X]) (N : ℕ) (h : ∀ n : ℕ, N ≤ n → p.eval (n:ℚ)=0) :
    p = 0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective
      (show Function.Injective (fun k : ℕ => ((N+k : ℕ):ℚ)) by
        intro i j hij
        dsimp at hij
        exact Nat.add_left_cancel (Nat.cast_injective hij))).mono
  rintro _ ⟨i,rfl⟩
  simp only [Set.mem_ofPred_eq, eval_zero]
  exact h _ (Nat.le_add_right N i)

theorem one_zero {u v : ℚ[X]} (huv : One u v) : u=0 ∧ v=0 := by
  obtain ⟨N,h⟩ := huv
  have hu : u = 0 := by
    by_contra hu
    apply first_obstruction u v hu
    apply zero_tail _ N
    intro n hn
    obtain h0 := h n hn
    obtain h1 := h (n+1) (by omega)
    obtain h2 := h (n+2) (by omega)
    push_cast at h1 h2
    rw [show (n:ℚ)+2=(n:ℚ)+1+1 by ring] at h2
    apply mul_right_cancel₀ (pos n).ne'
    rw [zero_mul]
    simp only [eval_mul,eval_sub,eval_add,eval_τ]
    linear_combination
      (v.eval (n:ℚ))*(v.eval ((n:ℚ)+1))*(v.eval ((n:ℚ)+1+1))*qJ n
       - (B.eval (n:ℚ))*(v.eval ((n:ℚ)+1))*(v.eval ((n:ℚ)+1+1))*h0
       - (Cc.eval (n:ℚ))*(v.eval (n:ℚ))*(v.eval ((n:ℚ)+1+1))*h1
       + (Cc.eval (n:ℚ))*(u.eval ((n:ℚ)+1))*(v.eval ((n:ℚ)+1+1))*h0
       - (D.eval (n:ℚ))*(v.eval (n:ℚ))*(v.eval ((n:ℚ)+1))*h2
       + (D.eval (n:ℚ))*(v.eval (n:ℚ))*(u.eval ((n:ℚ)+1+1))*h1
       - (D.eval (n:ℚ))*(u.eval ((n:ℚ)+1))*(u.eval ((n:ℚ)+1+1))*h0
  refine ⟨hu,zero_tail _ N ?_⟩
  intro n hn
  have e := h n hn
  rw [hu,eval_zero,zero_mul,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_right (pos _).ne'

theorem one_shift_zero {u v : ℚ[X]} (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → u.eval (n:ℚ)*aQ (n+1)+v.eval (n:ℚ)*aQ (n+2) = 0) :
    u = 0 ∧ v = 0 := by
  have h' : One (u.comp (X+C (-1))) (v.comp (X+C (-1))) := by
    refine ⟨N+1,?_⟩
    rintro (_|n) hn
    · omega
    simpa [eval_comp] using h n (by omega)
  simpa only [comp_X_add_C_eq_zero_iff] using one_zero h'

theorem two_zero {u v w : ℚ[X]} (h2 : Two u v w) : u=0 ∧ v=0 ∧ w=0 := by
  obtain ⟨N,h⟩ := h2
  have sub : (u*τ w*B - A*τ w*v - D*u*τ u)=0 ∧ (u*τ w*Cc - A*τ w*w - D*u*τ v)=0 := by
    apply one_shift_zero N
    intro n hn
    have p := h n (by omega)
    have q := h (n+1) (by omega)
    push_cast at q
    simp only [eval_mul,eval_sub,eval_add,eval_τ]
    linear_combination (u.eval (n:ℚ))*(w.eval ((n:ℚ)+1))*qJ n -
      (A.eval (n:ℚ))*(w.eval ((n:ℚ)+1))*p - (D.eval (n:ℚ))*(u.eval (n:ℚ))*q
  have uu : u=0 := by
    by_contra hu
    exact second_obstruction u v w hu sub.1 sub.2
  refine ⟨uu,?_⟩
  apply one_shift_zero N
  intro n hn
  have e := h n (by omega)
  rw [uu,eval_zero,zero_mul,zero_add] at e
  exact e

end A137644Minimal

