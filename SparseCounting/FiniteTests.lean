import SparseCounting.Average
import SparseCounting.BitLaw

/-!
# Testing a distribution of predictors on a finite input distribution

Pointwise error at most ε implies that a uniform finite input test
cannot force error strictly greater than ε on every realization.
The set of possible realizations can be infinite.
-/

noncomputable section
open Finset MeasureTheory
namespace SparseCounting

variable {Ω : Type*} {n : ℕ} {bad worse : Ω → Bits n → Prop} {ε δ : ℝ}

def TestBound (bad : Ω → Bits n → Prop) (ε : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (x : I → Bits n) (c : ℝ),
    (∀ ω, c ≤ chance (fun i ↦ bad ω (x i))) → c ≤ ε

theorem TestBound.mono (h : TestBound worse ε) (he : ε ≤ δ)
    (hb : ∀ ω z, bad ω z → worse ω z) : TestBound bad δ := by
  intro I fi ne x c hc
  exact (h I x c fun ω ↦ (hc ω).trans (chance_mono fun _ ↦ hb ω _)).trans he

theorem test_uniform [Fintype Ω] [Nonempty Ω]
    (h : ∀ z, chance (fun ω ↦ bad ω z) ≤ ε) : TestBound bad ε := by
  intro I fi ne x c hc
  have hu := avg_mono hc
  rw [avg_const, chance_swap (fun ω i ↦ bad ω (x i))] at hu
  exact hu.trans ((avg_mono fun i ↦ h (x i)).trans_eq (avg_const _))

/-- Measurable supersets preserve the given outer probabilities, so the
transfer needs no measurability assumption on the representation map. -/
theorem test_measure [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : ∀ z, μ.real {ω | bad ω z} ≤ ε) : TestBound bad ε := by
  classical
  intro I fi ne x c hc
  let E (i : I) := toMeasurable μ {ω | bad ω (x i)}
  let g (i : I) := (E i).indicator (1 : Ω → ℝ)
  have hi (i : I) (_ : i ∈ univ) : Integrable (g i) μ :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_toMeasurable _ _)
  have hu (i : I) : (∫ ω, g i ω ∂μ) ≤ ε := by
    unfold g E
    rw [integral_indicator_one (measurableSet_toMeasurable _ _),
      Measure.real_def, measure_toMeasurable]
    exact h (x i)
  have hl (ω : Ω) : c ≤ avg (fun i ↦ g i ω) := by
    refine (hc ω).trans (avg_mono ?_)
    intro i
    by_cases he : bad ω (x i)
    · have hin : ω ∈ E i := subset_toMeasurable μ {ω | bad ω (x i)} he
      simp [g, hin, flag_true he]
    · rw [flag_false he]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hm := integral_mono (integrable_const c)
    ((integrable_finsetSum univ hi).div_const (Fintype.card I : ℝ)) hl
  rw [integral_const, probReal_univ, one_smul, integral_div, integral_finsetSum univ hi] at hm
  exact hm.trans ((avg_mono hu).trans_eq (avg_const _))

theorem chance_product {I J : Type*} [Fintype I] [Fintype J] (P : I → J → Prop) :
    chance (fun ij : I × J ↦ P ij.1 ij.2) = avg (fun i ↦ chance (P i)) := by
  unfold chance avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div,
    ← div_mul_eq_div_div, mul_comm]

end SparseCounting
