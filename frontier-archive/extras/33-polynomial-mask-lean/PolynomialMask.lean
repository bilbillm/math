import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A finite, exact check of the algebraic mask used for local polynomial translation.
The rational-power decay lemmas also record how a numerical moment gap
implies decay. No analytic localization or kernel limit is formalized here.
-/

open Finset
open scoped BigOperators

namespace PolynomialMask

variable {S : Type*} [CommRing S]

def term (n j : ℕ) (z : S) : S :=
  (n.choose j : S) * z ^ j * (1 - z) ^ (n - j)

def mask (n k : ℕ) (z : S) : S :=
  ∑ j ∈ (range (n + 1)).filter (· ≤ k), term n j z

def tail (n k : ℕ) (z : S) : S :=
  ∑ j ∈ (range (n + 1)).filter (fun j => ¬ j ≤ k), term n j z

theorem binomial_sum (n : ℕ) (a b : S) :
    (∑ j ∈ range (n + 1), (n.choose j : S) * a ^ j * b ^ (n - j)) =
      (a + b) ^ n := by
  rw [add_pow]
  apply sum_congr rfl
  intro j _
  ring

theorem mask_add_tail (n k : ℕ) (z : S) :
    mask n k z + tail n k z = 1 := by
  calc
    mask n k z + tail n k z = ∑ j ∈ range (n + 1), term n j z := by
      unfold mask tail
      exact sum_filter_add_sum_filter_not (range (n + 1)) (· ≤ k) (term n · z)
    _ = (z + (1 - z)) ^ n := binomial_sum n z (1 - z)
    _ = 1 := by rw [show z + (1 - z) = 1 by ring, one_pow]

theorem real_mask_bounds (n k : ℕ) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    0 ≤ mask n k s ∧ mask n k s ≤ 1 := by
  have hun : 0 ≤ 1 - s := sub_nonneg.mpr hs₁
  have hn (j : ℕ) : 0 ≤ term n j s := by
    unfold term
    positivity
  have hmask : 0 ≤ mask n k s := sum_nonneg fun j _ => hn j
  have htail : 0 ≤ tail n k s := sum_nonneg fun j _ => hn j
  refine ⟨hmask, ?_⟩
  rw [← mask_add_tail n k s]
  exact le_add_of_nonneg_right htail

theorem norm_term (n j : ℕ) (z : ℂ) :
    ‖term n j z‖ = (n.choose j : ℝ) * ‖z‖ ^ j * ‖1 - z‖ ^ (n - j) := by
  simp [term, norm_pow]

theorem complex_inner_tail (n k : ℕ) (z : ℂ) {R : ℝ} (hR : 1 ≤ R) :
    ‖1 - mask n k z‖ * R ^ (k + 1) ≤ (R * ‖z‖ + ‖1 - z‖) ^ n := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have htail : 1 - mask n k z = tail n k z := by
    rw [← mask_add_tail n k z]
    ring
  rw [htail]
  unfold tail
  calc
    ‖∑ j ∈ (range (n + 1)).filter (fun j => ¬ j ≤ k), term n j z‖ * R ^ (k + 1)
        ≤ (∑ j ∈ (range (n + 1)).filter (fun j => ¬ j ≤ k), ‖term n j z‖) *
            R ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hR0 _)
    _ = ∑ j ∈ (range (n + 1)).filter (fun j => ¬ j ≤ k), ‖term n j z‖ * R ^ (k + 1) := by
          rw [sum_mul]
    _ ≤ ∑ j ∈ (range (n + 1)).filter (fun j => ¬ j ≤ k),
          (n.choose j : ℝ) * (R * ‖z‖) ^ j * ‖1 - z‖ ^ (n - j) := by
          apply sum_le_sum
          intro j hj
          have hkj : k + 1 ≤ j := Nat.succ_le_of_lt (lt_of_not_ge (mem_filter.mp hj).2)
          have hrp : R ^ (k + 1) ≤ R ^ j := pow_le_pow_right₀ hR hkj
          calc
            ‖term n j z‖ * R ^ (k + 1) ≤ ‖term n j z‖ * R ^ j :=
              mul_le_mul_of_nonneg_left hrp (norm_nonneg _)
            _ = (n.choose j : ℝ) * (R * ‖z‖) ^ j * ‖1 - z‖ ^ (n - j) := by
              rw [norm_term, mul_pow]
              ring
    _ ≤ ∑ j ∈ range (n + 1),
          (n.choose j : ℝ) * (R * ‖z‖) ^ j * ‖1 - z‖ ^ (n - j) := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
          intro j _ _
          positivity
    _ = (R * ‖z‖ + ‖1 - z‖) ^ n := binomial_sum n _ _

theorem complex_outer_mask (n k : ℕ) (z : ℂ) {R : ℝ} (hR : 1 ≤ R) :
    ‖mask n k z‖ ≤ (‖z‖ / R + ‖1 - z‖) ^ n * R ^ k := by
  have hR1 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  unfold mask
  calc
    ‖∑ j ∈ (range (n + 1)).filter (· ≤ k), term n j z‖
        ≤ ∑ j ∈ (range (n + 1)).filter (· ≤ k), ‖term n j z‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j ∈ (range (n + 1)).filter (· ≤ k),
          ((n.choose j : ℝ) * (‖z‖ / R) ^ j * ‖1 - z‖ ^ (n - j)) * R ^ k := by
          apply sum_le_sum
          intro j hj
          have hjk : j ≤ k := (mem_filter.mp hj).2
          have hrp : R ^ j ≤ R ^ k := pow_le_pow_right₀ hR hjk
          have hz : (‖z‖ / R) ^ j * R ^ j = ‖z‖ ^ j := by
            rw [← mul_pow, div_mul_cancel₀ _ hR1.ne']
          calc
            ‖term n j z‖ =
                ((n.choose j : ℝ) * (‖z‖ / R) ^ j * ‖1 - z‖ ^ (n - j)) * R ^ j := by
              rw [norm_term, ← hz]
              ring
            _ ≤ ((n.choose j : ℝ) * (‖z‖ / R) ^ j * ‖1 - z‖ ^ (n - j)) * R ^ k :=
              mul_le_mul_of_nonneg_left hrp (by positivity)
    _ ≤ ∑ j ∈ range (n + 1),
          ((n.choose j : ℝ) * (‖z‖ / R) ^ j * ‖1 - z‖ ^ (n - j)) * R ^ k := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
          intro j _ _
          positivity
    _ = (‖z‖ / R + ‖1 - z‖) ^ n * R ^ k := by
          rw [← sum_mul, binomial_sum]


/-- Algebraic large-deviation upper bound for the deviation from the inner plateau.
The hypotheses express a rational cutoff ratio and a strict moment gap when `q < 1`. -/
theorem inner_power_decay (n k a b : ℕ) (z : ℂ) {R q : ℝ}
    (hR : 1 ≤ R) (hcut : a * n ≤ (k + 1) * b)
    (hgap : (R * ‖z‖ + ‖1 - z‖) ^ b ≤ q * R ^ a) :
    ‖1 - mask n k z‖ ^ b ≤ q ^ n := by
  have hpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have h₁ := pow_le_pow_left₀ (by positivity :
    0 ≤ ‖1 - mask n k z‖ * R ^ (k + 1)) (complex_inner_tail n k z hR) b
  have h₁' : ‖1 - mask n k z‖ ^ b * R ^ ((k + 1) * b) ≤
      (R * ‖z‖ + ‖1 - z‖) ^ (b * n) := by
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm n b] using h₁
  have h₂ : (R * ‖z‖ + ‖1 - z‖) ^ (b * n) ≤ q ^ n * R ^ (a * n) := by
    simpa only [mul_pow, ← pow_mul] using
      pow_le_pow_left₀ (by positivity :
        0 ≤ (R * ‖z‖ + ‖1 - z‖) ^ b) hgap n
  have h₃ : R ^ (a * n) ≤ R ^ ((k + 1) * b) := pow_le_pow_right₀ hR hcut
  apply le_of_mul_le_mul_right _ (pow_pos hpos (a * n))
  exact (mul_le_mul_of_nonneg_left h₃ (pow_nonneg (norm_nonneg _) _)).trans (h₁'.trans h₂)

/-- Corresponding rational-moment decay for the outer cutoff itself. -/
theorem outer_power_decay (n k a b : ℕ) (z : ℂ) {R q : ℝ}
    (hR : 1 ≤ R) (hcut : k * b ≤ a * n)
    (hgap : (‖z‖ / R + ‖1 - z‖) ^ b * R ^ a ≤ q) :
    ‖mask n k z‖ ^ b ≤ q ^ n := by
  have hpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have h₁ : ‖mask n k z‖ ^ b ≤ (‖z‖ / R + ‖1 - z‖) ^ (b * n) * R ^ (k * b) := by
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm n b] using
      pow_le_pow_left₀ (norm_nonneg _) (complex_outer_mask n k z hR) b
  have h₂ : (‖z‖ / R + ‖1 - z‖) ^ (b * n) * R ^ (a * n) ≤ q ^ n := by
    simpa only [mul_pow, ← pow_mul] using
      pow_le_pow_left₀ (by positivity :
        0 ≤ (‖z‖ / R + ‖1 - z‖) ^ b * R ^ a) hgap n
  have h₃ : R ^ (k * b) ≤ R ^ (a * n) := pow_le_pow_right₀ hR hcut
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ (‖z‖ / R + ‖1 - z‖) ^ (b * n))).trans h₂)

end PolynomialMask

#print axioms PolynomialMask.mask_add_tail
#print axioms PolynomialMask.real_mask_bounds
#print axioms PolynomialMask.complex_inner_tail
#print axioms PolynomialMask.complex_outer_mask

#print axioms PolynomialMask.inner_power_decay
#print axioms PolynomialMask.outer_power_decay

