import SparseCounting.RectanglePrice

/-!
# From saturated price to rigidity

The approximation is estimated using both axes. For the error matrix
use half the height to charge the support and the remaining half to
apply the geometric upper bound. This is the argument of Section 2 of
Williams, Communication and Circuit Complexity Consequences of Fourier
Matrix Rigidity (December 2026).
-/

noncomputable section
open Matrix
namespace SparseCounting
namespace Fourier
variable {α β K : Type} [Fintype α] [Fintype β] [Field K]
  {F B E : Matrix α β K} {m a w : ℝ}

theorem RectanglePrice.approx_bound (P : RectanglePrice α β K m) (hb : B ≠ 0) (hw : 0 ≤ w) :
    P.cost B 1 w ≤ 2*m + w * Real.logb 2 B.rank := by
  have h := P.split hb (by norm_num : (0 : ℝ) ≤ 1) le_rfl le_rfl hw
  rw [add_zero, zero_add, P.rank_axis hb hw] at h
  have hu := P.upper hb (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  norm_num at hu
  linarith

theorem RectanglePrice.error_bound (P : RectanglePrice α β K m)
    (he : E ≠ 0) (ha : 16 ≤ a) (ham : a ≤ m)
    (hs : Real.logb 2 (supportSize E) ≤ 2*m-a) :
    P.cost E 1 (width m a) ≤ 2*m := by
  obtain ⟨hw,_,hq⟩ := width_bounds ha ham
  have h0 : (0 : ℝ) ≤ 1/2 := by norm_num
  have h := P.split he h0 le_rfl h0 hw.le
  rw [show (1/2 : ℝ)+1/2 = 1 by norm_num, zero_add, P.support_axis he h0] at h
  have hu := P.upper he h0 hw.le
  have hd := mul_le_mul_of_nonneg_right (half_height (width m a)) (show 0 ≤ m by linarith)
  linarith

theorem Saturates.rigidity {P : RectanglePrice α β K m}
    (hf : Saturates P F) (ha : 16 ≤ a) (ham : a ≤ m) (hd : F = B+E)
    (hs : E ≠ 0 → Real.logb 2 (supportSize E) ≤ 2*m-a) :
    Real.sqrt (m*a) / 7 < Real.logb 2 B.rank := by
  have hw := (width_bounds ha ham).1
  have hl : 2*m + 2*a/9 ≤ P.cost F 1 (width m a) := by
    rw [hf.2 (by norm_num) hw.le,one_pow]
    exact full_excess ha ham
  have he (h : E ≠ 0) := P.error_bound h ha ham (hs h)
  have hb : B ≠ 0 := by
    intro h
    rw [h,zero_add] at hd
    subst E
    exact (show 2*m < 2*m + 2*a/9 by linarith).not_ge (hl.trans (he hf.1))
  have hu := P.approx_bound hb hw.le
  refine width_gap ha ham (hl.trans ?_)
  by_cases h : E = 0
  · rw [hd,h,add_zero]
    exact hu.trans (le_add_of_nonneg_right (by positivity))
  have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (show (1 : ℝ) ≤ B.rank by exact_mod_cast (positive_rank hb : 1 ≤ B.rank))
  have hδ : 0 < 1 + width m a := by positivity
  have hsum := log_sum_bound hδ (P.add hb h (hd ▸ hf.1) (by norm_num) hw.le hδ)
  rw [hd]
  exact hsum.trans (add_le_add (max_le hu ((he h).trans
    (le_add_of_nonneg_right (mul_nonneg hw.le hlog)))) le_rfl)

/-- The strict rank estimate in terms of actual support and order. -/
theorem price_rigidity {N : ℕ} (hn : 0 < N)
    {P : RectanglePrice α β K (Real.logb 2 N)} (hf : Saturates P F)
    (ha : 16 ≤ a) (ham : a ≤ Real.logb 2 N) (hd : F = B+E)
    (hs : (supportSize E : ℝ) ≤ 2^(-a) * (N : ℝ)^2) :
    Real.sqrt (Real.logb 2 N * a) / 7 < Real.logb 2 B.rank :=
  hf.rigidity ha ham hd (fun he ↦ support_log hn he hs)

end Fourier
end SparseCounting
