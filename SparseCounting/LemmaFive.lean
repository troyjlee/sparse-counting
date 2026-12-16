import SparseCounting.CenterShift
import SparseCounting.SampleTail
import SparseCounting.TailBudget

/-!
# Lemma 5. Simultaneous coverage at the sampled bias

The coins are a uniform permutation and an independent uniform tuple of
positions, with replacement. The lookup uses only the count in that tuple.
-/

noncomputable section
open Finset
namespace SparseCounting

theorem chance_product_union {Ω Δ : Type} [Fintype Ω] [Fintype Δ] [Nonempty Ω] [Nonempty Δ]
    (P : Ω → Prop) (Q : Δ → Prop) {R : Ω × Δ → Prop}
    (h : ∀ i, R i → P i.1 ∨ Q i.2) : chance R ≤ chance P + chance Q := by
  refine (chance_mono h).trans ((chance_union _ _).trans_eq ?_)
  rw [chance_fst, chance_snd]

theorem combine_radii {x u v a b s C : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hC : 16 ≤ C) (hu : |x - u| ≤ 16 * a * s) (hv : |u - v| ≤ 8 * s * b) :
    |x - v| ≤ C * s * (a + b) := by
  refine (abs_sub_le x u v).trans ((add_le_add hu hv).trans ?_)
  calc
    _ ≤ 16 * s * (a+b) := by nlinarith [mul_nonneg hs hb]
    _ ≤ _ := by gcongr

namespace Layout

variable {n m k p T : ℕ} [hp : Fact p.Prime]

/-- The product mean at the empirical bias. The argument is a count,
so this is a single table for all inputs and all draws. -/
def sampleCenter [NeZero m] (L : Layout k) (hn : n ≤ 2^k) (t : Fin (m+1)) (j : L.plan.Slot) : ℝ :=
  center (sampleWord t) (L.observation hn j)

variable [NeZero n] [NeZero m]

theorem sample_shift (hn : n ≤ 2^k) (z : Bits n) (y : Bits m)
    {A : ℝ} (ha : 0 ≤ A) (h : Real.exp (-8 * A) ≤ affinity z y ^ m)
    (j : (dyadic p T k).plan.Slot) :
    let L := dyadic p T k
    |center z (L.observation hn j) - L.sampleCenter hn (weight y) j| ≤
      8 * L.plan.sigma k j * Real.sqrt (n * A / m) := by
  intro L
  rw [← affinity_sampleWord z y] at h
  exact center_shift (padded_mgf T hn 1 (fun _ ↦ bitLaw z) j)
    (padded_mgf T hn 1 (fun _ ↦ bitLaw (sampleWord (weight y))) j)
    (sigma_pos T k j) ha h

/-- Lemma 5, with any constant at least 16. The probability is expressed
as a failure fraction multiplied by the reciprocal target error. -/
theorem lemma_five (hn : n ≤ 2^k) (hu : 2^k ≤ 2*n) (hk : 4 ≤ k) (ht : T < 2^k)
    (z : Bits n) {A C : ℝ} (ha : 1 ≤ A) (hc : 16 ≤ C) :
    let L := dyadic p T k
    2 * (2 : ℝ)^A * chance (fun i : Equiv.Perm (Fin n) × (Fin m → Fin n) ↦ ¬ ∀ j,
      |(L.value (padding hn i.1) j z : ℝ) - L.sampleCenter hn (weight (z ∘ i.2)) j| ≤
        C * L.plan.sigma k j * (Real.sqrt (A + (L.plan.label k j : ℝ)) +
          Real.sqrt (n * A / m))) ≤ 1 := by
  intro L
  have hA : 0 ≤ A := by linarith
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (error_budget ha)
  refine le_trans ?_ (add_le_add (simultaneous_tail (p := p) hn hu hk ht z hA)
    (sample_tail (m := m) z (Real.exp_pos _).le))
  refine chance_product_union _ _ ?_
  intro i hi
  by_contra! h
  apply hi
  intro j
  exact combine_radii (L.plan.sigma_nonneg k j) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hc (h.1 j) (sample_shift hn z (z ∘ i.2) hA h.2 j)

end Layout
end SparseCounting
