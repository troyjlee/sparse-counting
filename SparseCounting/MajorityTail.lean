import SparseCounting.FairMoment
import SparseCounting.MiddleLayer
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Quantitative majority obstruction
-/

noncomputable section
namespace SparseCounting
variable {n h d s : ℕ} {a : ℝ}

theorem error_third (ha : Real.logb 2 3 ≤ a) : (2 : ℝ)^(-a) ≤ 1/3 := by
  rw [Real.rpow_neg (by norm_num), ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num)
    (by norm_num : (0 : ℝ) < 3)).ge.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha)

theorem large_tail (hn : 0 < n) (ha : 64 ≤ a) (hu : a ≤ 3 * n)
    (hh : (h : ℝ) ≤ Real.sqrt (n * a) / 256) :
    6/5 * (2 : ℝ)^(-a) ≤ chance (fun z : Bits n ↦ (ones z).card ≤ threshold n - h) := by
  have ha0 : 0 < a := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let t := Real.sqrt a / (3 * Real.sqrt n)
  have ht : 0 ≤ t := by unfold t; positivity
  have he : n * t^2 = a/9 := by
    unfold t
    rw [div_pow, mul_pow, Real.sq_sqrt ha0.le, Real.sq_sqrt hn'.le]
    field_simp
    norm_num
  have ht' : t^2 ≤ 1 := by
    apply le_of_mul_le_mul_left _ hn'
    linarith
  have hb : t * (2 * h) ≤ a/384 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
      (by norm_num : (0 : ℝ) ≤ 2)) ht).trans_eq ?_
    unfold t
    rw [Real.sqrt_mul hn'.le]
    field_simp
    nlinarith [Real.sq_sqrt ha0.le]
  refine le_trans ?_ (lower_from_moment _ (t := t) (x := a/384) ?_ ?_)
  · calc
      _ ≤ Real.exp (1/5) * (2 : ℝ)^(-a) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [Real.add_one_le_exp (1/5)]
      _ ≤ _ := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_le_exp]
        nlinarith [Real.log_two_gt_d9]
  · intro z hz
    have hzi : n ≤ 2 * (ones z).card + 2*h := by unfold threshold at hz; omega
    have hz' : (n : ℝ) ≤ 2 * ((ones z).card : ℝ) + 2*h := by exact_mod_cast hzi
    exact (mul_le_mul_of_nonneg_left (by unfold imbalance; linarith) ht).trans hb
  · refine le_trans ?_ (fair_lower n ht')
    have hg : 1 ≤ n * (t^2/4) - a/384 := by linarith
    have hx : 1 ≤ Real.exp (a/384) := Real.one_le_exp_iff.mpr (by positivity)
    calc
      _ ≤ Real.exp (a/384) * Real.exp (n * (t^2/4) - a/384) := by
        nlinarith [Real.add_one_le_exp (n * (t^2/4) - a/384)]
      _ = _ := by rw [← Real.exp_add, add_sub_cancel]

theorem majority_tail (hn : 0 < n) (ha : Real.logb 2 3 ≤ a) (hu : a ≤ 3 * n)
    (hh : (h : ℝ) ≤ Real.sqrt (n * a) / 256) :
    6/5 * (2 : ℝ)^(-a) ≤ chance (fun z : Bits n ↦ (ones z).card ≤ threshold n - h) := by
  rcases le_total 64 a with he | he
  · exact large_tail hn he hu hh
  refine le_trans (by linarith [error_third ha] : 6/5 * (2 : ℝ)^(-a) ≤ 2/5) (small_tail hn ?_)
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hh
  have hs : Real.sqrt a ≤ 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

/-- Lemma 6. The field and the sparsity bound are arbitrary. -/
theorem lemma_six {K : Type*} [Field K] {f : Bits n → K}
    (hn : 0 < n) (ha : Real.logb 2 3 ≤ a) (hu : a ≤ 3*n)
    (hf : Sparse f d s) (hd : d < h) (hh : (h : ℝ) ≤ Real.sqrt (n*a)/256) :
    6/5 * (2 : ℝ)^(-a) ≤ chance (fun z ↦ f z ≠ majority K z) := by
  have ht : h ≤ threshold n := by
    have hs : Real.sqrt (n*a) ≤ 2 * n := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
    have hx : 2*h ≤ n := by exact_mod_cast (show 2*(h : ℝ) ≤ n by linarith)
    unfold threshold
    omega
  refine (majority_tail hn ha hu hh).trans ?_
  rw [chance_fraction, chance_fraction, bottom_count, bottom_card]
  exact div_le_div_of_nonneg_right (by exact_mod_cast majority_errors hf hd ht)
    (Nat.cast_nonneg _)

end SparseCounting
