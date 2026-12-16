import SparseCounting.Average
import SparseCounting.Majority
import SparseCounting.Variance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exponential moments of a sum of fair signs
-/

noncomputable section
open Finset
namespace SparseCounting

variable {n : ℕ}

def imbalance (z : Bits n) : ℝ := n - 2 * ((ones z).card : ℝ)

theorem imbalance_flip (z : Bits n) : imbalance (flipBits z) = -imbalance z := by
  have h : (ones z).card ≤ n := by simpa using card_le_univ (ones z)
  rw [imbalance, imbalance, ones_flipBits, Nat.cast_sub h]
  ring

theorem fair_moment (n : ℕ) (t : ℝ) :
    avg (fun z : Bits n ↦ Real.exp (t * imbalance z)) = Real.cosh t ^ n := by
  let f (b : Bool) := if b then -t else t
  have he (z : Bits n) : t * imbalance z = ∑ i, f (z i) := by
    have hf (i) : f (z i) = t - (if z i then 2*t else 0) := by
      unfold f
      cases z i <;> simp
      ring
    simp_rw [hf]
    rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    unfold imbalance ones
    ring
  unfold avg
  simp_rw [he, Real.exp_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n ↦ Bool) (fun _ b ↦ Real.exp (f b))]
  simp only [prod_const, card_univ, Fintype.card_fin, Fintype.sum_bool, f, Bits,
    Real.cosh_eq, div_pow]
  simp [add_comm]

theorem fair_upper (n : ℕ) (t : ℝ) :
    avg (fun z : Bits n ↦ Real.exp (t * imbalance z)) ≤ Real.exp (n * (t^2/2)) := by
  rw [fair_moment, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.cosh_pos t).le (Real.cosh_le_exp_half_sq t) _

theorem fair_lower (n : ℕ) {t : ℝ} (ht : t^2 ≤ 1) :
    Real.exp (n * (t^2/4)) ≤ avg (fun z : Bits n ↦ Real.exp (t * imbalance z)) := by
  rw [fair_moment, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  refine (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_
  refine le_trans (b := 1 + t^2/2) ?_ ?_
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht)]
  · rw [Real.cosh_eq]
    linarith [exp_pair_lower t]

/-- Truncating the exponential moment at x gives a lower bound on the
probability of any event containing the upper tail of the sign sum. -/
theorem lower_from_moment (P : Bits n → Prop) {t x : ℝ}
    (h : ∀ z, ¬ P z → t * imbalance z ≤ x)
    (hg : 1 + Real.exp x ≤ avg (fun z : Bits n ↦ Real.exp (t * imbalance z))) :
    Real.exp (-(n * ((2*t)^2/2))) ≤ chance P := by
  let f (z : Bits n) := Real.exp (t * imbalance z)
  have hm : avg f ≤ avg (fun z ↦ flag (P z) * f z) + Real.exp x := by
    rw [← avg_const (Ω := Bits n) (Real.exp x), ← avg_add]
    apply avg_mono
    intro z
    by_cases hz : P z
    · rw [flag_true hz, one_mul]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [flag_false hz, zero_mul, zero_add]
      exact Real.exp_le_exp.mpr (h z hz)
  have hu : 1 ≤ avg (fun z ↦ flag (P z) * f z) := le_of_add_le_add_right (hg.trans hm)
  have hs : avg (fun z ↦ f z ^ 2) ≤ Real.exp (n * ((2*t)^2/2)) := by
    have he (z) : f z ^ 2 = Real.exp (2*t * imbalance z) := by
      unfold f
      rw [sq]
      rw [← Real.exp_add]
      ring_nf
    simp_rw [he]
    exact fair_upper n (2*t)
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  exact (one_le_pow₀ hu).trans ((avg_cauchy P f).trans
    (mul_le_mul_of_nonneg_left hs (chance_nonneg P)))

end SparseCounting
