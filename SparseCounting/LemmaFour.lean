import SparseCounting.PaddedMGF
import SparseCounting.Variance
import SparseCounting.ScaleBounds

/-!
# Lemma 4 for the stored values of a padded Boolean input

All scales and constants are determined by the plan, before specifying the
product measure or the permutation. The estimates therefore apply unchanged
at every common Bernoulli bias, including the endpoints.
-/

open MeasureTheory ProbabilityTheory

namespace SparseCounting.Layout

variable {p T k n : ℕ} [hp : Fact p.Prime]

theorem sigma_pos (T k : ℕ) : ∀ j : (dyadic p T k).plan.Slot,
    0 < (dyadic p T k).plan.sigma k j := by
  rw [dyadic]
  by_cases h : 1 < k ∧ T < 2 ^ k
  · rw [dite_eq_left h]
    let t := (dyadic p T (half k)).plan
    have hK : 0 < (blocks k : ℝ) := by unfold blocks; positivity
    have hM : 0 < (↑(p ^ promotion p k : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos hp.out.pos
    intro j
    change Bool × t.Slot at j
    obtain ⟨b, j⟩ := j
    cases b with
    | false =>
      exact mul_pos (Real.sqrt_pos.mpr hK)
        (add_pos_of_nonneg_of_pos (t.sigma_nonneg (half k) j) hM)
    | true => exact mul_pos (Real.sqrt_pos.mpr hK) (pow_pos hM 2)
  · rw [dite_eq_right h]
    exact fun _ ↦ rootSize_pos k

/-- Lemma 4 together with the moment, variance and tail bounds used in
Lemma 5. The slotwise tail here is for independent inputs. -/
theorem lemma_four (hT : 1 ≤ T) (hn : n ≤ 2 ^ k) (π : Equiv.Perm (Fin n))
    (ν : Fin n → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)] :
    let L := dyadic p T k
    let t := L.plan
    let μ := Measure.pi ν
    t.sigma k t.mainSlot ≤ (1 + scaleConstant p) * rootSize k ∧
    t.sideMass k ≤ scaleConstant p * rootSize k / root16 T ∧
    ∀ j : t.Slot,
      let V := fun z ↦ (L.value (padding hn π) j z : ℝ)
      let s := t.sigma k j
      0 < s ∧ CenteredMGF μ V s ∧ variance V μ ≤ s ^ 2 ∧
      ∀ u : ℝ, 0 ≤ u →
        μ.real {z | u * s ≤ |V z - ∫ x, V x ∂μ|} ≤ 2 * Real.exp (-(u ^ 2) / 2) := by
  obtain ⟨hm, hs⟩ := scale_bounds (p := p) hT k
  refine ⟨hm, hs, ?_⟩
  intro j
  have hv := padded_mgf (p := p) T hn π ν j
  have hpos := sigma_pos (p := p) T k j
  exact ⟨hpos, hv, hv.variance_bound, fun _ hu ↦ hv.tail hpos hu⟩

end SparseCounting.Layout
