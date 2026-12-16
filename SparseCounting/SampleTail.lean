import SparseCounting.Likelihood

/-!
# A two-sided sampling bound in Hellinger affinity

On each side use the bad word closest in bias to the true input as a
comparison distribution. Its likelihood dominates the true likelihood on
that entire side of the bad event. This avoids a union bound over counts.
-/
noncomputable section
open Finset
namespace SparseCounting

variable {n m : ℕ} [NeZero n] [NeZero m]

theorem sample_side (z : Bits n) (b : Bool) {δ : ℝ} (hδ : 0 ≤ δ) :
    chance (fun x : Fin m → Fin n ↦
      freq z b ≤ freq (z ∘ x) b ∧ affinity z (z ∘ x) ^ m < δ) ≤ δ := by
  classical
  let P (y : Bits m) := freq z b ≤ freq y b ∧ affinity z y ^ m < δ
  let S := univ.filter P
  rw [sample_event z P]
  by_cases hs : S.Nonempty
  · obtain ⟨w, hw, hmin⟩ := exists_min_image S (fun y ↦ freq y b) hs
    obtain ⟨hp, hq⟩ := (mem_filter.mp hw).2
    refine le_trans ?_ hq.le
    rw [affinity_pow]
    apply sum_le_sum
    intro y _
    by_cases hy : P y
    · rw [flag_true hy, mul_one]
      apply (sq_le_sq₀ (likelihood_nonneg z y) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (mul_nonneg (likelihood_nonneg z y) (likelihood_nonneg w y)), sq]
      exact mul_le_mul_of_nonneg_left
        (likelihood_mono z w y b hp (hmin y (mem_filter.mpr ⟨mem_univ _, hy⟩)))
        (likelihood_nonneg _ _)
    · rw [flag_false hy, mul_zero]
      exact Real.sqrt_nonneg _
  · have hp (y : Bits m) : ¬P y := fun h ↦ hs ⟨y, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    simpa [flag_false (hp _)] using hδ

theorem sample_tail (z : Bits n) {δ : ℝ} (hδ : 0 ≤ δ) :
    chance (fun x : Fin m → Fin n ↦ affinity z (z ∘ x) ^ m < δ) ≤ 2 * δ := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (sample_side (m := m) z true hδ) (sample_side (m := m) z false hδ))
  refine le_trans ?_ (chance_union _ _)
  apply chance_mono
  intro x h
  rcases le_total (freq z true) (freq (z ∘ x) true) with he | he
  · exact Or.inl ⟨he, h⟩
  · exact Or.inr ⟨by linarith [freq_sum z, freq_sum (z ∘ x)], h⟩

end SparseCounting
