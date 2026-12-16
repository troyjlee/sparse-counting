import SparseCounting.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Summing the increases in the normalized scales

We multiply the excess by the sixteenth root of the cutoff before summing.
At every active level this leaves a summable geometric factor.
-/

noncomputable section
open Finset

namespace SparseCounting

def root16 (n : ℕ) : ℝ := (n : ℝ) ^ ((↑(16 : ℕ) : ℝ)⁻¹)

theorem root16_nonneg (n : ℕ) : 0 ≤ root16 n := by
  unfold root16
  positivity

theorem root16_pow (n : ℕ) : root16 n ^ 16 = (n : ℝ) :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide)

theorem root16_ge_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ root16 n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by positivity)

theorem root16_two : 1 < root16 2 :=
  Real.one_lt_rpow (by norm_num) (by positivity)

theorem cutoff_le {T k : ℕ} (h : T < 2 ^ k) : root16 T ≤ root16 2 ^ k := by
  have ha := root16_nonneg 2
  apply (pow_le_pow_iff_left₀ (root16_nonneg _) (by positivity) (by decide : 16 ≠ 0)).mp
  rw [root16_pow, ← pow_mul, Nat.mul_comm, pow_mul, root16_pow]
  exact_mod_cast h.le

/-- The minimum promotion factor rounds up by at most a factor p. -/
theorem promotion_le {p k : ℕ} (hp : 2 ≤ p) (hk : 1 < k) :
    (↑(p ^ promotion p k : ℕ) : ℝ) ≤ (p : ℝ) * root16 2 ^ k := by
  have h₁ : 1 < p ^ 16 := Nat.one_lt_pow (by decide) hp
  have h₂ : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
  have ht := Nat.pow_pred_clog_lt_self h₁ h₂
  have hs := Nat.succ_pred_eq_of_pos (Nat.clog_pos h₁ h₂)
  have hpow : (p ^ promotion p k) ^ 16 ≤ p ^ 16 * 2 ^ k := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    calc
      _ = p ^ 16 * (p ^ 16) ^ (Nat.clog (p ^ 16) (2 ^ k)).pred := by
        rw [← pow_succ']
        exact congrArg (fun t ↦ (p ^ 16) ^ t) hs.symm
      _ ≤ _ := Nat.mul_le_mul_left _ ht.le
  have ha := root16_nonneg 2
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 16 ≠ 0)).mp
  rw [mul_pow, ← pow_mul (root16 2), Nat.mul_comm k, pow_mul, root16_pow]
  exact_mod_cast hpow

/-- A child has length at least the square root of the parent length. -/
theorem rootSize_lower (k : ℕ) : (root16 2 ^ k) ^ 4 ≤ rootSize (half k) := by
  unfold rootSize
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [← pow_mul, show 4 * 4 = 16 by rfl, ← pow_mul, Nat.mul_comm k, pow_mul, root16_pow,
    show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity), ← pow_mul]
  norm_num only [Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) (by unfold half; omega)

def scaleTerm (p k : ℕ) : ℝ :=
  2 * (p : ℝ)^2 * ((k : ℝ) + 1)^2 * (root16 2)⁻¹ ^ k

theorem scaleTerm_nonneg (p k : ℕ) : 0 ≤ scaleTerm p k := by
  have h := root16_nonneg 2
  unfold scaleTerm
  positivity

theorem scaleTerm_summable (p : ℕ) : Summable (scaleTerm p) := by
  have hr : ‖(root16 2)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (root16_nonneg 2))]
    exact inv_lt_one_of_one_lt₀ root16_two
  have f (d : ℕ) := summable_pow_mul_geometric_of_norm_lt_one d hr
  refine (((f 2).add (((f 1).mul_left 2).add (f 0))).mul_left (2 * (p : ℝ)^2)).congr ?_
  intro k
  unfold scaleTerm
  ring

def scaleConstant (p : ℕ) : ℝ := ∑' k, scaleTerm p k

theorem scaleConstant_nonneg (p : ℕ) : 0 ≤ scaleConstant p :=
  tsum_nonneg (scaleTerm_nonneg p)

/-- The cutoff-weighted increase, divided by the square root of the child
length, is bounded by one term of a series independent of T. -/
theorem scale_increase {p k T J : ℕ} (hp : 2 ≤ p) (hk : 1 < k) (ht : T < 2 ^ k)
    (hJ : J ≤ k + 1) :
    let M : ℝ := ↑(p ^ promotion p k : ℕ)
    root16 T * (J * (M + M^2) * (k + 1)) ≤ rootSize (half k) * scaleTerm p k := by
  intro M
  let u := root16 2 ^ k
  have hu : 0 < u := pow_pos (zero_lt_one.trans root16_two) _
  have hM : 1 ≤ M := by
    have hm : 1 ≤ p ^ promotion p k := Nat.one_le_pow _ _ (by omega)
    unfold M
    exact_mod_cast hm
  have hj : (J : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hJ
  have hx : M + M^2 ≤ 2 * ((p : ℝ) * u)^2 := by
    have h : M ≤ (p : ℝ) * u := promotion_le hp hk
    calc
      _ ≤ 2 * M^2 := by nlinarith
      _ ≤ _ := by gcongr
  have hT := root16_nonneg T
  have hm : 0 ≤ M := by linarith
  calc
    _ ≤ u * (((k : ℝ) + 1) * (2 * ((p : ℝ) * u)^2) * (k + 1)) := by
      have ht' : root16 T ≤ u := cutoff_le ht
      gcongr
    _ = u^4 * scaleTerm p k := by
      unfold scaleTerm
      rw [inv_pow]
      change _ = u^4 * (2 * (p : ℝ)^2 * ((k : ℝ) + 1)^2 * u⁻¹)
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (rootSize_lower k) (scaleTerm_nonneg p k)

end SparseCounting
