import Std

/-!
# Mathar's recurrence for the binomial sum OEIS A137644

Source: https://oeis.org/A137644, revision 45, formula of 2026-12-11.
This file is self-contained in Lean 4.36.0 (Std only).
The public statements are A137644.mathar and A137644.ode.
The key intermediate result is A137644.prefix_identity.
All signs and polynomial arithmetic are in Int; only the indices are Nat.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace A137644

/-- Binomial coefficients over the integers, defined by Pascal's rule with
    zero extension past the right edge. -/
def choose : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose n k + choose n (k+1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_vanish (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | rfl | omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose, ih k (by omega), ih (k+1) (by omega)]; rfl

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose, ih, choose_vanish n (n+1) (by omega)]; rfl

theorem choose_complement (x y : Nat) : choose (x+y) x = choose (x+y) y := by
  induction x generalizing y with
  | zero => rw [Nat.zero_add, choose_zero, choose_self]
  | succ x ih =>
    induction y with
    | zero => rw [Nat.add_zero, choose_zero, choose_self]
    | succ y hy =>
      rw [show x+1+(y+1) = (x+(y+1))+1 by omega, choose, choose, ih (y+1)]
      rw [show x+1+y = x+(y+1) by omega] at hy
      rw [hy, Int.add_comm]

theorem diagonal (n k : Nat) :
    ((n : Int)+1) * choose n k = ((k : Int)+1) * choose (n+1) (k+1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rw [choose_vanish 0 (k+1) (by omega), choose_vanish 1 (k+1+1) (by omega)]; grind
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      rw [choose_zero] at h
      rw [choose_zero, choose, choose_zero]
      grind
    | succ k =>
      have h := ih k
      have g := ih (k+1)
      rw [choose] at h g
      rw [choose, choose, choose, choose]
      grind

theorem vertical (n k : Nat) :
    ((n : Int)+1) * choose n k = ((n : Int)+1-k) * choose (n+1) k := by
  cases k with
  | zero => rw [choose_zero, choose_zero]; grind
  | succ k =>
    have h := diagonal n k
    rw [choose] at h ⊢
    grind

/-- The five coefficient functions proposed by R. J. Mathar (OEIS A137644). -/
def C₀ (n : Int) := 45*n*(n-1)
def C₁ (n : Int) := -2*(157*n-66)*(n-1)
def C₂ (n : Int) := 12*(-3*n^2+21*n-26)
def C₃ (n : Int) := -2*(14*n+3)*(n-2)
def C₄ (n : Int) := -4*(2*n-5)*(n-3)

/-- A cleared denominator factor and the numerator of one vertical shift. -/
def b (n k : Int) := (n+k)^2
def r (n k : Int) := n*(n-k)

def D (n k : Int) := b n k * b (n-1) k * b (n-2) k * b (n-3) k
def H (k : Int) := 2*k^2*(2*k-1)

/-- Result of clearing the four vertical shifts with D. -/
def P (n k : Int) :=
  C₀ n * D n k +
  C₁ n * (r n k * b (n-1) k * b (n-2) k * b (n-3) k) +
  C₂ n * (r n k * r (n-1) k * b (n-2) k * b (n-3) k) +
  C₃ n * (r n k * r (n-1) k * r (n-2) k * b (n-3) k) +
  C₄ n * (r n k * r (n-1) k * r (n-2) k * r (n-3) k)

/-- Explicit telescoping polynomial, degree five in k. -/
def Q (n k : Int) :=
  -n*(n-1) * (
     9*k^5
   + (133*n-129)*k^4
   + (534*n^2-1468*n+693)*k^3
   + (982*n^3-4682*n^2+6215*n-1791)*k^2
   + (881*n^4-6228*n^3+14731*n^2-12746*n+2490)*k
   + (n-3)*(n-2)*(341*n^3-1628*n^2+2015*n-540))

theorem certificate (n k : Int) :
    (n-k) * b (n-3) k * Q n (k+1) - H k * Q n k = P n k := by
  unfold P D r b Q H C₀ C₁ C₂ C₃ C₄
  grind
#print axioms certificate

theorem adjacent (n k : Nat) :
    ((k : Int)+1) * choose n (k+1) = ((n : Int)-k) * choose n k := by
  have h := diagonal n k
  rw [choose] at h
  grind

/-- Extended summand: the second lower index 2k encodes the finite support. -/
def F (n k : Nat) := choose (n+k) k * choose (n+k) (2*k)

theorem F_vanish (n k : Nat) (h : n < k) : F n k = 0 := by
  unfold F
  rw [choose_vanish (n+k) (2*k) (by omega), Int.mul_zero]

theorem F_original (n k : Nat) (h : k ≤ n) :
    F n k = choose (n+k) k * choose (n+k) (n-k) := by
  have h' := choose_complement (2*k) (n-k)
  rw [show 2*k+(n-k) = n+k by omega] at h'
  unfold F
  rw [h']

theorem shift_n (n k : Nat) :
    b ((n : Int)+1) k * F n k = r ((n : Int)+1) k * F (n+1) k := by
  have h := vertical (n+k) k
  have g := vertical (n+k) (2*k)
  unfold F b r
  rw [show n+1+k = n+k+1 by omega]
  grind

theorem shift_k (n k : Nat) :
    H ((k : Int)+1) * F n (k+1) =
      b (n : Int) ((k : Int)+1) * ((n : Int)-k) * F n k := by
  have h := diagonal (n+k) k
  have g := diagonal (n+k) (2*k+1)
  have u := adjacent (n+k) (2*k)
  unfold F b H
  rw [show 2*(k+1) = 2*k+1+1 by omega]
  grind

/-- A half-open sum, i.e. Σ_{k < m} f(k). -/
def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m+1 => total f m + f m

/-- The original OEIS definition, including the lower index n-k. -/
def a (n : Nat) := total (fun k => choose (n+k) k * choose (n+k) (n-k)) (n+1)

theorem total_congr (m : Nat) (f g : Nat → Int) (h : ∀ k, k < m → f k = g k) :
    total f m = total g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [total, total, ih (fun k hk => h k (by omega)), h m (by omega)]

theorem total_F (n m : Nat) (h : n < m) : total (F n) m = a n := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases eq : m = n
    · subst m
      unfold a
      apply total_congr
      intro k hk
      exact F_original n k (by omega)
    · rw [total, ih (by omega), F_vanish n m (by omega), Int.add_zero]

/-- The conjectured left-hand side, at n+4, on a variable sequence f. -/
def L (n : Nat) (f : Nat → Int) : Int :=
  C₀ ((n : Int)+4) * f (n+4) + C₁ ((n : Int)+4) * f (n+3) +
  C₂ ((n : Int)+4) * f (n+2) + C₃ ((n : Int)+4) * f (n+1) +
  C₄ ((n : Int)+4) * f n

/-- Truncate all five sums at the same (exclusive) endpoint m. -/
def S (n m : Nat) := L n (fun i => total (F i) m)

theorem S_succ (n k : Nat) :
    S n (k+1) = S n k + L n (fun i => F i k) := by
  unfold S L
  simp only [total]
  grind

theorem clear_shifts (n k : Nat) :
    D ((n : Int)+4) k * L n (fun i => F i k) = P ((n : Int)+4) k * F (n+4) k := by
  have h₁ := shift_n (n+3) k
  have h₂ := shift_n (n+2) k
  have h₃ := shift_n (n+1) k
  have h₄ := shift_n n k
  unfold P L D
  grind

theorem b_pos (n : Int) (k : Nat) (hn : 0 < n) : b n k ≠ 0 := by
  unfold b
  exact Int.pow_ne_zero (by omega)

theorem move_D (n k : Int) :
    b (n-3) k * D n (k+1) = b n (k+1) * D n k := by
  unfold D b
  grind

/-- Denominator-free, stronger prefix version of the telescoping identity. -/
theorem prefix_identity (n m : Nat) :
    D ((n : Int)+4) m * S n m = H m * Q ((n : Int)+4) m * F (n+4) m := by
  induction m with
  | zero => simp [S, L, total, H]
  | succ k ih =>
    have ht : D ((n : Int)+4) k * S n (k+1) =
        ((n : Int)+4-k) * b ((n : Int)+4-3) k * Q ((n : Int)+4) ((k : Int)+1)
        * F (n+4) k := by
      rw [S_succ, Int.mul_add, ih, clear_shifts, ← certificate]
      grind
    have hp := b_pos ((n : Int)+4-3) k (by omega)
    have hu := move_D ((n : Int)+4) k
    have hv := shift_k (n+4) k
    apply (Int.mul_eq_mul_left_iff hp).mp
    grind

theorem recurrence_shifted (n : Nat) : L n a = 0 := by
  have hp : D ((n : Int)+4) (n+5 : Nat) ≠ 0 := by
    unfold D
    repeat' first | apply Int.mul_ne_zero | apply b_pos _ _ (by omega)
  have h := prefix_identity n (n+5)
  rw [F_vanish (n+4) (n+5) (by omega), Int.mul_zero] at h
  have u : S n (n+5) = 0 := (Int.mul_eq_mul_left_iff hp).mp (by rw [h, Int.mul_zero])
  unfold S L at u
  simp only [total_F (n+4) (n+5) (by omega), total_F (n+3) (n+5) (by omega),
      total_F (n+2) (n+5) (by omega), total_F (n+1) (n+5) (by omega),
      total_F n (n+5) (by omega)] at u
  exact u

/-- Mathar's full recurrence at every index for which the five terms exist. -/
theorem mathar (n : Nat) (hn : 4 ≤ n) :
    let t := (n : Int)
    45*t*(t-1)*a n - 2*(157*t-66)*(t-1)*a (n-1)
      + 12*(-3*t^2+21*t-26)*a (n-2) - 2*(14*t+3)*(t-2)*a (n-3)
      - 4*(2*t-5)*(t-3)*a (n-4) = 0 := by
  have h := recurrence_shifted (n-4)
  unfold L C₀ C₁ C₂ C₃ C₄ at h
  grind

#print axioms mathar


/-- A formal series is its coefficient function. X is multiplication by the
    indeterminate, d is the formal derivative. -/
abbrev Series := Nat → Int

def X (f : Series) : Series
  | 0 => 0
  | j+1 => f j

def d (f : Series) (j : Nat) : Int := ((j : Int)+1) * f (j+1)

/-- Coefficient function of
   (45-314x-36x²-28x³-8x⁴)f'' + (-496+72x-146x²-28x³)f' + (48-90x-12x²)f. -/
def odeLhs (f : Series) (j : Nat) : Int :=
    45*d (d f) j - 314*X (d (d f)) j - 36*X (X (d (d f))) j
  - 28*X (X (X (d (d f)))) j - 8*X (X (X (X (d (d f))))) j
  - 496*d f j + 72*X (d f) j - 146*X (X (d f)) j - 28*X (X (X (d f))) j
  + 48*f j - 90*X f j - 12*X (X f) j

/-- An explicit differential equation, coefficient by coefficient. -/
theorem ode : ∀ j : Nat, odeLhs a j = 0
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | j+4 => by
    have h := recurrence_shifted (j+2)
    unfold L C₀ C₁ C₂ C₃ C₄ at h
    simp only [odeLhs, X, d]
    grind

#print axioms ode

end A137644

