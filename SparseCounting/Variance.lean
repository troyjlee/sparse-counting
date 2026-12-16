import SparseCounting.CenteredMGF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The variance used in the sensitivity estimate

Symmetrize the exponential moment and compare slopes at zero in the
variable x = t² / 2. Only the scalar exponential is differentiated.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace SparseCounting

theorem exp_pair_lower (x : ℝ) : 2 + x ^ 2 ≤ Real.exp x + Real.exp (-x) := by
  have h : |x| / 2 ≤ Real.sinh (|x| / 2) := Real.self_le_sinh_iff.mpr (by positivity)
  have hs := pow_le_pow_left₀ (by positivity) h 2
  have he := Real.cosh_two_mul (|x| / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cosh_abs, Real.cosh_sq,
    Real.cosh_eq] at he
  rw [div_pow, sq_abs] at hs
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {s : ℝ}

theorem second_moment_bound (h : HasSubgaussianMGF X (sqScale s) μ) (t : ℝ) :
    2 + t ^ 2 * (∫ ω, X ω ^ 2 ∂μ) ≤ 2 * Real.exp (s ^ 2 * t ^ 2 / 2) := by
  have hx : MemLp X 2 μ := by simpa using h.memLp 2
  have hl := hx.integrable_sq.const_mul (t ^ 2)
  have he := h.integrable_exp_mul t
  have hf := h.integrable_exp_mul (-t)
  have hm : (∫ ω, (2 : ℝ) + t ^ 2 * X ω ^ 2 ∂μ) ≤
      ∫ ω, Real.exp (t * X ω) + Real.exp (-t * X ω) ∂μ := by
    apply integral_mono ((integrable_const _).add hl) (he.add hf)
    intro ω
    change 2 + t ^ 2 * X ω ^ 2 ≤ Real.exp (t * X ω) + Real.exp (-t * X ω)
    simpa only [mul_pow, neg_mul] using exp_pair_lower (t * X ω)
  rw [integral_add (integrable_const _) hl, integral_const_mul, integral_add he hf] at hm
  have hu := add_le_add (h.mgf_le t) (h.mgf_le (-t))
  rw [neg_sq, ← two_mul] at hu
  simp only [integral_const, probReal_univ, one_smul] at hm
  exact hm.trans hu

theorem CenteredMGF.variance_bound (h : CenteredMGF μ X s) :
    variance X μ ≤ s ^ 2 := by
  rw [variance_eq_integral h.integrable.aemeasurable]
  let Y : Ω → ℝ := fun ω ↦ X ω - ∫ x, X x ∂μ
  change (∫ ω, Y ω ^ 2 ∂μ) ≤ _
  have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (s ^ 2 * x)) (s ^ 2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (s ^ 2)).exp
  apply ge_of_tendsto (hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _))
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  simp only [zero_add, mul_zero, Real.exp_zero, smul_eq_mul]
  rw [le_inv_mul_iff₀ hx]
  have he := second_moment_bound (X := Y) (s := s) h (Real.sqrt (2 * x))
  rw [Real.sq_sqrt (by positivity), show s ^ 2 * (2 * x) / 2 = s ^ 2 * x by ring] at he
  linarith

end SparseCounting
