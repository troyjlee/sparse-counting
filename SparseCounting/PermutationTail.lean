import SparseCounting.Quarters

/-!
# Concentration under a uniform permutation of a fixed input

The means in this bound are still product-law means at the true bias.
-/
noncomputable section
open MeasureTheory Finset

namespace SparseCounting

variable {n : ℕ} [NeZero n]

theorem component_tail (z : Bits n) (g : Bits n → ℝ) {s r : ℝ}
    (hs : 0 < s) (hr : 0 ≤ r) (hg : CenteredMGF (productLaw z n) g s)
    (locality : ∃ S : Finset (Fin n), 2 * S.card ≤ n ∧ ∀ x y, agrees S x y → g x = g y) :
    chance (fun σ : Equiv.Perm (Fin n) ↦ r * s < |g (z ∘ σ) - center z g|) ≤
      4 * Real.exp (-(r^2) / 2) := by
  obtain ⟨S, hS, he⟩ := locality
  let P (x : Bits n) := r * s ≤ |g x - center z g|
  have hp : DependsOn S P := by
    intro x y ha
    unfold P
    rw [he x y ha]
  refine (chance_mono (Q := fun σ : Equiv.Perm (Fin n) ↦ P (z ∘ σ))
    (fun _ h ↦ h.le)).trans ((permutation_domination z S hS P hp).trans ?_)
  exact (mul_le_mul_of_nonneg_left (hg.tail hs hr) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
    (by ring)

/-- The union bound needs no independence among the four partial sums. -/
theorem Layout.Quartered.tail {z : Bits n} {f : Bits n → ℝ} {s r : ℝ}
    (h : Quartered z f s) (hs : 0 < s) (hr : 0 ≤ r) :
    chance (fun σ : Equiv.Perm (Fin n) ↦ r * s < |f (z ∘ σ) - center z f|) ≤
      16 * Real.exp (-(r^2) / 32) := by
  obtain ⟨g, he, hg⟩ := h
  let bad (q : Fin 4) (σ : Equiv.Perm (Fin n)) :=
    r / 4 * s < |g q (z ∘ σ) - center z (g q)|
  have hu (σ : Equiv.Perm (Fin n)) (hb : r * s < |f (z ∘ σ) - center z f|) :
      ∃ q, bad q σ := by
    by_contra! hn
    apply hb.not_ge
    rw [he, funext he, center_sum, ← sum_sub_distrib]
    calc
      _ ≤ ∑ q, |g q (z ∘ σ) - center z (g q)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q : Fin 4, r / 4 * s := sum_le_sum fun q _ ↦ le_of_not_gt (hn q)
      _ = _ := by simp; ring
  refine (chance_mono hu).trans ((chance_exists bad).trans ?_)
  calc
    _ ≤ ∑ _q : Fin 4, 4 * Real.exp (-((r / 4)^2) / 2) :=
      sum_le_sum fun q _ ↦ component_tail z (g q) hs (by positivity) (hg q).1 (hg q).2
    _ = _ := by
      rw [show -((r / 4)^2) / 2 = -(r^2) / 32 by ring]
      simp
      ring

/-- The permutation estimate of Section 3 with prefactor 16. -/
theorem Layout.permutation_tail {p T k : ℕ} [hp : Fact p.Prime]
    (hn : n ≤ 2^k) (hu : 2^k ≤ 2*n) (hk : 4 ≤ k) (ht : T < 2^k) (z : Bits n)
    (j : (dyadic p T k).plan.Slot) {r : ℝ} (hr : 0 ≤ r) :
    let L := dyadic p T k
    chance (fun σ : Equiv.Perm (Fin n) ↦
      r * L.plan.sigma k j < |(L.value (padding hn σ) j z : ℝ) - center z (L.observation hn j)|) ≤
      16 * Real.exp (-(r^2) / 32) := by
  intro L
  simp_rw [perm_observation]
  exact (dyadic_quartered hn hu hk ht z j).tail (sigma_pos T k j) hr

end SparseCounting
