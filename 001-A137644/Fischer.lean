import A137644

/-!
# Comparing the four-step conjecture with the earlier jOEIS recurrence

Source: G. Fischer, A137644.java, commit c755e55be77837a322de6409756cbfa4df734678
(2025-06-26), constructor data and HolonomicRecurrence.java documentation.
All polynomial coefficients are transcribed in the low-to-high order in the
source. This comparison is downstream of the proof, not an assumption in it.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace A137644

/-- Left side encoded by the four nonconstant coefficient rows in jOEIS. -/
def J (u : Nat → Int) (n : Nat) : Int :=
  let t := (n : Int)
  (516 - 1442*t + 1152*t^2 - 280*t^3) * u (n-3)
  + (-488 + 1220*t - 1012*t^2 + 280*t^3) * u (n-2)
  + (2064 - 7392*t + 7848*t^2 - 2520*t^3) * u (n-1)
  + (565*t - 915*t^2 + 350*t^3) * u n

/-- Left side of Mathar's relation, applied to any integer sequence. -/
def M (u : Nat → Int) (n : Nat) : Int :=
  let t := (n : Int)
  45*t*(t-1)*u n - 2*(157*t-66)*(t-1)*u (n-1)
  + 12*(-3*t^2+21*t-26)*u (n-2) - 2*(14*t+3)*(t-2)*u (n-3)
  - 4*(2*t-5)*(t-3)*u (n-4)

/-- This is an identity of operators; the sequence u is arbitrary. -/
theorem bridge (u : Nat → Int) (n : Nat) (hn : 4 ≤ n) :
    9*J u n + 2*J u (n-1) = (70*(n : Int)-113) * M u n := by
  unfold J M
  grind

/-- If the jOEIS recurrence holds, Mathar's recurrence follows. -/
theorem of_fischer (u : Nat → Int) (hj : ∀ k, 3 ≤ k → J u k = 0)
    (n : Nat) (hn : 4 ≤ n) : M u n = 0 := by
  have e := bridge u n hn
  rw [hj n (by omega), hj (n-1) (by omega)] at e
  have nz : 70*(n : Int)-113 ≠ 0 := by omega
  apply (Int.mul_eq_mul_left_iff nz).mp
  rw [← e, Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.add_zero]

/-- The converse only requires one compatible starting value. -/
theorem to_fischer (u : Nat → Int) (hm : ∀ k, 4 ≤ k → M u k = 0)
    (base : J u 3 = 0) (n : Nat) (hn : 3 ≤ n) : J u n = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 2
    · subst n
      exact base
    · have e := bridge u (n+1) (by omega)
      rw [hm (n+1) (by omega), Int.mul_zero, Nat.add_sub_cancel, ih (by omega)] at e
      omega

/-- The old jOEIS rule follows for the original binomial sum. -/
theorem fischer (n : Nat) (hn : 3 ≤ n) : J a n = 0 :=
  to_fischer a (fun k hk => mathar k hk) (by decide) n hn

#print axioms bridge
#print axioms of_fischer
#print axioms to_fischer
#print axioms fischer

end A137644

