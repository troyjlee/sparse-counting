import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith

/-!
# Centered subgaussian bounds in units of standard deviation

Mathlib's `HasSubgaussianMGF` takes the squared scale and a centered
variable. The operations below also take care of centering the new variable.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace SparseCounting

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ} {s t : ℝ}

def sqScale (s : ℝ) : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩

def CenteredMGF (μ : Measure Ω) (X : Ω → ℝ) (s : ℝ) : Prop :=
  HasSubgaussianMGF (fun ω ↦ X ω - ∫ x, X x ∂μ) (sqScale s) μ

namespace CenteredMGF

theorem congr (h : CenteredMGF μ X s) (he : ∀ ω, X ω = Y ω) : CenteredMGF μ Y s :=
  funext he ▸ h

theorem mono (h : CenteredMGF μ X s) (hs : 0 ≤ s) (ht : s ≤ t) :
    CenteredMGF μ X t := by
  unfold CenteredMGF at h ⊢
  refine ⟨h.integrable_exp_mul, fun r ↦ (h.mgf_le r).trans ?_⟩
  change Real.exp (s ^ 2 * r ^ 2 / 2) ≤ Real.exp (t ^ 2 * r ^ 2 / 2)
  gcongr

theorem mgf_bound (h : CenteredMGF μ X s) (r : ℝ) :
    (∫ ω, Real.exp (r * (X ω - ∫ x, X x ∂μ)) ∂μ) ≤ Real.exp (s ^ 2 * r ^ 2 / 2) :=
  HasSubgaussianMGF.mgf_le h r

/-- Both tails, in units of the scale. -/
theorem tail [IsProbabilityMeasure μ] (h : CenteredMGF μ X s) (hs : 0 < s)
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | u * s ≤ |X ω - ∫ x, X x ∂μ|} ≤ 2 * Real.exp (-(u ^ 2) / 2) := by
  unfold CenteredMGF at h
  have he : -((u * s)^2) / (2 * (↑(sqScale s) : ℝ)) = -(u ^ 2) / 2 := by
    change -((u * s)^2) / (2 * s^2) = _
    field_simp
  have hl := h.measure_ge_le (mul_nonneg hu hs.le)
  have hr := h.neg.measure_ge_le (mul_nonneg hu hs.le)
  rw [he] at hl hr
  simp only [le_abs, Set.ofPred_or, two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add hl hr)

variable [IsProbabilityMeasure μ]

theorem integrable (h : CenteredMGF μ X s) : Integrable X μ := by
  unfold CenteredMGF at h
  have ht := h.integrable.add (integrable_const (∫ x, X x ∂μ))
  simpa [Pi.add_def] using ht

/-- Hoeffding on [-s,s]. The convenient scale s allows an interval
larger than the actual range of a nonnegative summand. -/
theorem bounded (hs : 0 ≤ s) (hm : Measurable X) (hb : ∀ ω, 0 ≤ X ω ∧ X ω ≤ s) :
    CenteredMGF μ X s := by
  have ht : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-s) s :=
    ae_of_all _ fun ω ↦ ⟨(neg_nonpos.mpr hs).trans (hb ω).1, (hb ω).2⟩
  have he : (‖s - -s‖₊ / 2)^2 = sqScale s := by
    apply NNReal.eq
    rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_two, coe_nnnorm, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    change ((s - -s) / 2)^2 = s^2
    ring
  unfold CenteredMGF
  rw [← he]
  exact hasSubgaussianMGF_of_mem_Icc hm.aemeasurable ht

/-- No independence is needed for subtraction. -/
theorem sub (hx : CenteredMGF μ X s) (hy : CenteredMGF μ Y t)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : CenteredMGF μ (fun ω ↦ X ω - Y ω) (s + t) := by
  have hi := integral_sub hx.integrable hy.integrable
  unfold CenteredMGF at hx hy ⊢
  have he : ((sqScale s).sqrt + (sqScale t).sqrt)^2 = sqScale (s + t) := by
    apply NNReal.eq
    rw [NNReal.coe_pow, NNReal.coe_add, Real.coe_sqrt, Real.coe_sqrt]
    change (Real.sqrt (s^2) + Real.sqrt (t^2))^2 = (s + t)^2
    rw [Real.sqrt_sq hs, Real.sqrt_sq ht]
  rw [← he]
  refine (hx.add hy.neg).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.neg_apply, hi]
  ring

theorem add_indep (hx : CenteredMGF μ X s) (hy : CenteredMGF μ Y t)
    (h : IndepFun X Y μ) {u : ℝ} (hu : s^2 + t^2 = u^2) :
    CenteredMGF μ (fun ω ↦ X ω + Y ω) u := by
  have hi := integral_add hx.integrable hy.integrable
  have hi' := h.comp (measurable_id.sub_const (∫ x, X x ∂μ))
    (measurable_id.sub_const (∫ x, Y x ∂μ))
  unfold CenteredMGF at hx hy ⊢
  have he : sqScale s + sqScale t = sqScale u := NNReal.eq hu
  rw [← he]
  refine (hx.add_of_indepFun hy hi').congr (ae_of_all _ fun ω ↦ ?_)
  rw [hi]
  ring

/-- An induction-friendly independence condition also used on disjoint blocks. -/
theorem partial_sum {ι : Type*} (S : Finset ι) (f : ι → Ω → ℝ)
    (hi : ∀ i (U : Finset ι), i ∉ U → IndepFun (f i) (fun ω ↦ ∑ j ∈ U, f j ω) μ)
    (hf : ∀ i, CenteredMGF μ (f i) s) :
    CenteredMGF μ (fun ω ↦ ∑ i ∈ S, f i ω) (Real.sqrt S.card * s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [CenteredMGF, sqScale]
    exact HasSubgaussianMGF.fun_zero
  | @insert i U h ih =>
    simp only [sum_insert h, card_insert_of_notMem h]
    apply (hf i).add_indep ih (hi i U h)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Nat.cast_add, Nat.cast_one]
    ring

end CenteredMGF
end SparseCounting
