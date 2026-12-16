import SparseCounting.FiniteLaw
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The Bernoulli product law induced by a fixed input

The one-bit law draws a uniform coordinate. There is no restriction on its
bias, so the all-zero and all-one inputs are included.
-/
noncomputable section
open MeasureTheory Finset

namespace SparseCounting

theorem event_atoms {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (P : α → Prop) :
    μ.real {x | P x} = ∑ x, μ.real {x} * flag (P x) := by
  classical
  rw [← integral_indicator_one (Set.to_countable _).measurableSet,
    integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h, Set.indicator, flag, smul_eq_mul]

variable {n m : ℕ}

def tally (S : Finset (Fin n)) (y : Bits n) (b : Bool) : ℝ :=
  ∑ i ∈ S, flag (y i = b)

def freq (z : Bits n) (b : Bool) : ℝ := chance (fun i ↦ z i = b)

theorem tally_sum (S : Finset (Fin n)) (y : Bits n) :
    tally S y true + tally S y false = S.card := by
  unfold tally
  rw [← sum_add_distrib]
  calc
    _ = ∑ _i ∈ S, (1 : ℝ) := by
      apply sum_congr rfl
      intro i _
      cases y i <;> simp [flag]
    _ = _ := by simp

theorem freq_nonneg (z : Bits n) (b : Bool) : 0 ≤ freq z b := chance_nonneg _

variable [NeZero n]

theorem freq_le (z : Bits n) (b : Bool) : freq z b ≤ 1 := chance_le_one _

theorem tally_univ (z : Bits n) (b : Bool) :
    tally univ z b = n * freq z b := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  unfold freq chance avg tally
  rw [Fintype.card_fin, mul_div_cancel₀ _ hn]

theorem freq_sum (z : Bits n) : freq z true + freq z false = 1 := by
  have h := tally_sum univ z
  rw [tally_univ, tally_univ, card_univ, Fintype.card_fin, ← mul_add] at h
  exact mul_left_cancel₀ (by exact_mod_cast (NeZero.ne n) : (n : ℝ) ≠ 0) (h.trans (mul_one _).symm)

def bitLaw (z : Bits n) : Measure Bool :=
  (PMF.uniformOfFintype (Fin n)).toMeasure.map z

instance bitLaw_prob (z : Bits n) : IsProbabilityMeasure (bitLaw z) where
  measure_univ := by
    rw [bitLaw, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

theorem bitLaw_atom (z : Bits n) (b : Bool) : (bitLaw z).real {b} = freq z b := by
  rw [Measure.real_def, bitLaw, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _), ← Measure.real_def]
  change (PMF.uniformOfFintype (Fin n)).toMeasure.real {i | z i = b} = _
  rw [event_atoms]
  unfold freq chance avg
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv, mul_comm]

def productLaw (z : Bits n) (m : ℕ) : Measure (Bits m) :=
  Measure.pi (fun _ : Fin m ↦ bitLaw z)

instance productLaw_prob (z : Bits n) (m : ℕ) : IsProbabilityMeasure (productLaw z m) := by
  unfold productLaw
  infer_instance

def likelihood (z : Bits n) (y : Bits m) : ℝ := ∏ i, freq z (y i)

omit [NeZero n] in
theorem likelihood_nonneg (z : Bits n) (y : Bits m) : 0 ≤ likelihood z y :=
  prod_nonneg fun _ _ ↦ freq_nonneg _ _

theorem product_atom (z : Bits n) (y : Bits m) :
    (productLaw z m).real {y} = likelihood z y := by
  rw [Measure.real_def, productLaw, Measure.pi_singleton, ENNReal.toReal_prod]
  exact prod_congr rfl fun i _ ↦ bitLaw_atom z (y i)

theorem product_event (z : Bits n) (P : Bits m → Prop) :
    (productLaw z m).real {y | P y} = ∑ y, likelihood z y * flag (P y) := by
  simp only [event_atoms, product_atom]

def center (z : Bits n) (f : Bits m → ℝ) : ℝ := ∫ y, f y ∂productLaw z m

theorem center_sum {ι : Type} [Fintype ι] (z : Bits n) (g : ι → Bits m → ℝ) :
    center z (fun y ↦ ∑ i, g i y) = ∑ i, center z (g i) :=
  integral_finsetSum univ (fun _ _ ↦ Integrable.of_finite)

end SparseCounting
