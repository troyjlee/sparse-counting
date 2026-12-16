import SparseCounting.Affinity
import SparseCounting.CenteredMGF

/-!
# Moving the center between two product laws

Take opposite exponential tilts of the same observable. In their geometric
mean the observable cancels. The remaining factors involve only the
affinity, the two centers and the tilt parameter.
-/

noncomputable section
open Finset MeasureTheory
namespace SparseCounting

theorem tilted_am_gm {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (x u v t : ℝ) :
    2 * (Real.sqrt (p*q) * Real.exp (t * (u-v) / 2)) ≤
      p * Real.exp (-t * (x-u)) + q * Real.exp (t * (x-v)) := by
  let a := p * Real.exp (-t * (x-u))
  let b := q * Real.exp (t * (x-v))
  have he : (Real.sqrt (p*q) * Real.exp (t * (u-v) / 2))^2 = a*b := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hp hq), sq, ← Real.exp_add]
    unfold a b
    rw [mul_mul_mul_comm p _ q _, ← Real.exp_add]
    ring_nf
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, he]
  change 2^2 * (a*b) ≤ (a+b)^2
  nlinarith [sq_nonneg (a-b)]

variable {n m d : ℕ} [NeZero n] [NeZero m] {s : ℝ}

theorem centered_sum_bound {z : Bits n} {f : Bits d → ℝ}
    (h : CenteredMGF (productLaw z d) f s) (t : ℝ) :
    ∑ y, likelihood z y * Real.exp (t * (f y - center z f)) ≤ Real.exp (s^2 * t^2 / 2) := by
  have h' := h.mgf_bound t
  rw [integral_fintype Integrable.of_finite] at h'
  simpa only [product_atom, smul_eq_mul, center] using h'

/-- A two-law bound valid for every tilt, including negative tilts. -/
theorem affinity_center {z : Bits n} {w : Bits m} {f : Bits d → ℝ}
    (hz : CenteredMGF (productLaw z d) f s) (hw : CenteredMGF (productLaw w d) f s)
    (t : ℝ) :
    affinity z w ^ d * Real.exp (t * (center z f - center w f) / 2) ≤
      Real.exp (s^2 * t^2 / 2) := by
  have hl := centered_sum_bound hz (-t)
  rw [neg_sq] at hl
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [two_mul (Real.exp _), affinity_pow, sum_mul, mul_sum]
  refine le_trans ?_ (add_le_add hl (centered_sum_bound hw t))
  rw [← sum_add_distrib]
  exact sum_le_sum fun y _ ↦ tilted_am_gm (likelihood_nonneg z y) (likelihood_nonneg w y)
    (f y) (center z f) (center w f) t

theorem shift_inequality {z : Bits n} {w : Bits m} {f : Bits d → ℝ}
    (hz : CenteredMGF (productLaw z d) f s) (hw : CenteredMGF (productLaw w d) f s)
    {A : ℝ} (h : Real.exp (-8 * A) ≤ affinity z w ^ m) (t : ℝ) :
    m * t * (center z f - center w f) ≤ m * s^2 * t^2 + 16 * d * A := by
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le h d
  rw [← pow_mul, Nat.mul_comm, pow_mul] at hh
  have hb := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (affinity_nonneg z w) d)
    (Real.exp_pos _).le) (affinity_center hz hw t) m
  rw [mul_pow] at hb
  have hc := (mul_le_mul_of_nonneg_right hh
    (pow_nonneg (Real.exp_pos (t * (center z f - center w f) / 2)).le m)).trans hb
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
    Real.exp_le_exp] at hc
  linarith

/-- Optimize the tilt at the signed difference divided by twice the
variance proxy. This includes constant input and sample words. -/
theorem center_shift {z : Bits n} {w : Bits m} {f : Bits d → ℝ}
    (hz : CenteredMGF (productLaw z d) f s) (hw : CenteredMGF (productLaw w d) f s)
    (hs : 0 < s) {A : ℝ} (hA : 0 ≤ A) (h : Real.exp (-8 * A) ≤ affinity z w ^ m) :
    |center z f - center w f| ≤ 8 * s * Real.sqrt (d * A / m) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hb := shift_inequality hz hw h ((center z f - center w f) / (2*s^2))
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp at hb ⊢
  linarith

end SparseCounting
