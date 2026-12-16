import SparseCounting.Obstruction

/-!
# Converting the finite restriction bound to base-two logarithms
-/

noncomputable section
namespace SparseCounting

theorem log_two_pow (k : ℕ) : Real.logb 2 ((2 : ℝ)^k) = k := by
  rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

theorem log_three_bounds : 1 ≤ Real.logb 2 3 ∧ Real.logb 2 3 ≤ 2 := by
  constructor
  · exact (Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)).mpr (by norm_num)
  · exact (Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)).mpr (by norm_num)

theorem log_size {r : ℝ} {h s : ℕ} (hr : 0 < r) (hs : r^h ≤ 20 * s) :
    (h : ℝ) * Real.logb 2 r ≤ 5 + Real.logb 2 s := by
  have hs' : 0 < (s : ℝ) := by linarith [pow_pos hr h]
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (pow_pos hr h) hs
  have hc := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 20) (by norm_num : (20 : ℝ) ≤ 2^5)
  rw [log_two_pow] at hc
  rw [Real.logb_pow, Real.logb_mul (by norm_num) hs'.ne'] at hl
  push_cast at hc
  linarith

theorem height_bounds {n : ℕ} {a : ℝ} (ha : Real.logb 2 3 ≤ a) (hu : a ≤ n) :
    let H := Real.sqrt (n*a)
    Real.sqrt n ≤ H ∧ H ≤ n ∧ H^2 = n*a := by
  have ha' := log_three_bounds.1.trans ha
  have hn := Nat.cast_nonneg (α := ℝ) n
  exact ⟨Real.sqrt_le_sqrt (le_mul_of_one_le_right hn ha'),
    Real.sqrt_le_iff.mpr ⟨hn, by nlinarith⟩, Real.sq_sqrt (mul_nonneg hn (by linarith))⟩

theorem scale_floor {x c : ℝ} (hc : 0 < c) (hx : c ≤ x) :
    1 ≤ ⌊x/c⌋₊ ∧ (⌊x/c⌋₊ : ℝ) ≤ x/c ∧ x ≤ 2*c*⌊x/c⌋₊ := by
  have hh : 1 ≤ x/c := (one_le_div hc).mpr hx
  have he : 1 ≤ ⌊x/c⌋₊ := Nat.le_floor (by simpa)
  have he' : (1 : ℝ) ≤ ⌊x/c⌋₊ := by exact_mod_cast he
  refine ⟨he, Nat.floor_le (by linarith), ?_⟩
  have h := (div_le_iff₀ hc).mp (show x/c ≤ 2 * (⌊x/c⌋₊ : ℝ) by
    linarith [Nat.lt_floor_add_one (x/c)])
  linarith

end SparseCounting
