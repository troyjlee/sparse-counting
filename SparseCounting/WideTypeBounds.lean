import SparseCounting.WideTypeMass
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

/-!
# Probability and entropy estimates for words of a prescribed type

With mᵢ = M pᵢ, the probability of the exact type is in
[(M+1)^(−r), 1]. Consequently the logarithm of its cardinality differs
from M times the entropy by at most r log(M+1). Zero counts are allowed.
-/

open Finset
noncomputable section
namespace SparseCounting.Wide.TypeCount

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {M : ℕ} {m : ι → ℕ} {p : ι → ℝ}

theorem word_pos (hm : ∑ i, m i = M) : 0 < Fintype.card (Word M m) := by
  rw [word_card hm]
  exact Nat.multinomial_pos _ _

/-- This normalization also holds for the empty word. -/
theorem mass_real (hm : ∑ i, m i = M) (hp : ∀ i, (m i : ℝ) = M * p i) :
    (mass M m m : ℝ) =
      (Fintype.card (Word M m) * ∏ i, p i ^ m i) * (M : ℝ)^M := by
  simp only [mass, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, hp, mul_pow, prod_mul_distrib,
    prod_pow_eq_pow_sum, hm]
  ring

/-- Sharp enough polynomial bounds with no Stirling approximation. -/
theorem probability_bounds (hm : ∑ i, m i = M) (hp : ∀ i, (m i : ℝ) = M * p i) :
    (((M : ℝ) + 1)^Fintype.card ι)⁻¹ ≤
      Fintype.card (Word M m) * ∏ i, p i ^ m i ∧
    Fintype.card (Word M m) * ∏ i, p i ^ m i ≤ 1 := by
  obtain ⟨hi, hlo⟩ := mass_bounds hm
  have hi' := Nat.cast_le (α := ℝ) |>.mpr hi
  have hlo' := Nat.cast_le (α := ℝ) |>.mpr hlo
  rw [mass_real hm hp, Nat.cast_pow] at hi'
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, mass_real hm hp] at hlo'
  have hpos : 0 < (M : ℝ)^M := by
    by_cases h : M = 0
    · simp [h]
    · positivity
  constructor
  · rw [inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
    apply (mul_le_mul_iff_left₀ hpos).mp
    rw [one_mul, mul_assoc]
    exact hlo'
  · apply (mul_le_mul_iff_left₀ hpos).mp
    rwa [one_mul]

/-- Entropy with the usual convention 0 log 0 = 0. -/
def entropy (p : ι → ℝ) : ℝ := -∑ i, p i * Real.log (p i)

omit [DecidableEq ι] [Fintype ι] in
private theorem prob_power_ne_zero (hp : ∀ i, (m i : ℝ) = M * p i) (i : ι) :
    p i ^ m i ≠ 0 := by
  by_cases hi : p i = 0
  · have hmi : m i = 0 := by simpa [hi] using hp i
    simp [hmi]
  · exact pow_ne_zero _ hi

theorem log_probability (hm : ∑ i, m i = M) (hp : ∀ i, (m i : ℝ) = M * p i) :
    Real.log (Fintype.card (Word M m) * ∏ i, p i ^ m i) =
      Real.log (Fintype.card (Word M m)) - M * entropy p := by
  have hpos : (Fintype.card (Word M m) : ℝ) ≠ 0 := by
    exact_mod_cast (word_pos hm).ne'
  have hprod : ∀ i ∈ univ, p i ^ m i ≠ 0 := fun i _ ↦ prob_power_ne_zero hp i
  rw [Real.log_mul hpos (prod_ne_zero_iff.mpr hprod), Real.log_prod hprod, entropy,
    mul_neg, sub_neg_eq_add, mul_sum]
  simp only [Real.log_pow, hp, mul_assoc]

/-- Explicit finite-length version of log h = M H(p) + O(r log M). -/
theorem log_word_bounds (hm : ∑ i, m i = M) (hp : ∀ i, (m i : ℝ) = M * p i) :
    M * entropy p - Fintype.card ι * Real.log ((M : ℝ) + 1) ≤
      Real.log (Fintype.card (Word M m)) ∧
    Real.log (Fintype.card (Word M m)) ≤ M * entropy p := by
  obtain ⟨hl, hu⟩ := probability_bounds hm hp
  have hl' := Real.log_le_log (by positivity) hl
  have hu' := Real.log_le_log ((show 0 < (((M : ℝ)+1)^Fintype.card ι)⁻¹ by positivity).trans_le hl) hu
  rw [Real.log_inv, Real.log_pow, log_probability hm hp] at hl'
  rw [log_probability hm hp, Real.log_one, sub_nonpos] at hu'
  refine ⟨?_, hu'⟩
  rw [le_sub_iff_add_le, add_comm, ← sub_eq_add_neg] at hl'
  exact hl'

end SparseCounting.Wide.TypeCount
