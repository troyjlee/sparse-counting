import SparseCounting.LowerScale

/-!
# The aspect ratio in Williams's rigidity estimate

Write m for the base-two logarithm of the order of the transform.
The width w makes m w² = a/2. We keep a strict inequality in the
last step, including at the endpoint a = 16.
-/

noncomputable section
namespace SparseCounting
namespace Fourier
variable {m a w d : ℝ}

def width (m a : ℝ) : ℝ := Real.sqrt (a / (2*m))

theorem width_bounds (ha : 16 ≤ a) (ham : a ≤ m) :
    0 < width m a ∧ (width m a)^2 ≤ 1/2 ∧ m*(width m a)^2 = a/2 := by
  have hm : 0 < m := by linarith
  have ha' : 0 < a := by linarith
  unfold width
  refine ⟨by positivity, ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by linarith), by field_simp⟩

theorem half_height (w : ℝ) : Real.sqrt ((1/2)^2+w^2) ≤ 1/2+w^2 := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [sq_nonneg (w^2)]⟩

theorem unit_height (hw : w^2 ≤ 1/2) :
    1 + 4/9 * w^2 ≤ Real.sqrt (1+w^2) := by
  rw [Real.le_sqrt (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg w)]

theorem full_excess (ha : 16 ≤ a) (ham : a ≤ m) :
    2*m + 2*a/9 ≤ (1 + Real.sqrt (1 + (width m a)^2))*m := by
  obtain ⟨_,hw,hq⟩ := width_bounds ha ham
  linarith [mul_le_mul_of_nonneg_right (unit_height hw) (show 0 ≤ m by linarith)]

theorem width_gap (ha : 16 ≤ a) (ham : a ≤ m)
    (h : 2*m + 2*a/9 ≤ 2*m + width m a * d + (1+width m a)) :
    Real.sqrt (m*a) / 7 < d := by
  obtain ⟨hw,hu,hq⟩ := width_bounds ha ham
  have ht : width m a < 3/4 := by nlinarith
  have hd : a/9 < width m a * d := by linarith
  have hm : 0 < m := by linarith
  have he : (width m a * Real.sqrt (m*a))^2 = a^2/2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith [congrArg (fun x ↦ x*a) hq]
  have hx : width m a * Real.sqrt (m*a) ≤ 3*a/4 := by
    nlinarith [sq_nonneg a]
  apply lt_of_mul_lt_mul_left _ hw.le
  linarith

/-- A logarithmic form of subadditivity at a fixed placement. -/
theorem log_sum_bound {x y z δ : ℝ} (hd : 0 < δ)
    (h : (2 : ℝ)^(z/δ) ≤ 2^(x/δ) + 2^(y/δ)) : z ≤ max x y + δ := by
  have hu (t : ℝ) (ht : t ≤ max x y) :
      (2 : ℝ)^(t/δ) ≤ 2^((max x y)/δ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right ht hd.le)
  have he := h.trans (add_le_add (hu x (le_max_left _ _)) (hu y (le_max_right _ _)))
  rw [← mul_two, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)] at he
  rw [Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2),div_le_iff₀ hd,
    add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at he
  exact he

end Fourier
end SparseCounting
