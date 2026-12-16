import SparseCounting.Compose

/-!
# One step with independent finite coins

The outer coins choose a permutation, sample positions, and a list of
windows for every proposed sample count. For each fixing of the outer
coins the sample is a fixed Boolean input to the inner predictor.
-/

open Finset

namespace SparseCounting

variable {Ω Δ : Type*} [Fintype Ω] [Fintype Δ]

/-- Union bound with a separate inner event for each fixed outer coin.
All inequalities count outcomes, so no real-valued probability is needed. -/
theorem failures_pair {E : ℕ} (bad : Ω × Δ → Prop) (outer : Ω → Prop)
    (inner : Ω → Δ → Prop)
    (hbad : ∀ i j, bad (i, j) → outer i ∨ inner i j)
    (ho : 2 * E * failures outer ≤ Fintype.card Ω)
    (hi : ∀ i, 2 * E * failures (inner i) ≤ Fintype.card Δ) :
    E * failures bad ≤ Fintype.card (Ω × Δ) := by
  classical
  have hu : failures bad ≤ Fintype.card Δ * failures outer + ∑ i, failures (inner i) := by
    rw [failures_eq, Fintype.sum_prod_type, failures_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [failures_eq]
    by_cases h : outer i
    · rw [ite_eq_left h, Nat.mul_one]
      apply le_trans _ (Nat.le_add_right _ _)
      exact (Finset.sum_le_sum (s := univ) (fun j _ ↦
        show (if bad (i, j) then 1 else 0) ≤ 1 by split <;> decide)).trans_eq (by simp)
    · rw [ite_eq_right h, Nat.mul_zero, Nat.zero_add]
      apply Finset.sum_le_sum
      intro j _
      by_cases hb : bad (i, j)
      · simp [hb, (hbad i j hb).resolve_left h]
      · simp [hb]
  have hs : 2 * E * (∑ i, failures (inner i)) ≤ Fintype.card Ω * Fintype.card Δ := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (s := univ) (fun i _ ↦ hi i)).trans_eq (by simp)
  rw [Fintype.card_prod]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← Nat.mul_assoc, Nat.two_mul (Fintype.card Ω * Fintype.card Δ)]
  refine (Nat.mul_le_mul_left _ hu).trans ?_
  rw [Nat.mul_add, Nat.mul_left_comm (2 * E) (Fintype.card Δ)]
  exact Nat.add_le_add ((Nat.mul_le_mul_left _ ho).trans_eq (Nat.mul_comm _ _)) hs

namespace Layout

variable {n m p T k : ℕ} [hp : Fact p.Prime]

/-- Conditional sampling step for simultaneous count indicators. If the
windows and sample predictor each fail with probability at most 1/(2E),
the larger predictor fails with probability at most 1/E at each input. -/
theorem sample_distribution (hT : 2 ≤ T) (hn : n ≤ 2 ^ k)
    (σ : Ω → Equiv.Perm (Fin n)) (x : Ω → Fin m → Fin n)
    (a r : Ω → Fin (m + 1) → (dyadic p T k).plan.Slot → ℕ)
    (P : Δ → Table m (ZMod p)) {d D s E : ℕ}
    (hs : ∀ j, (P j).size ≤ s) (hd : ∀ j, (P j).DegreeLE d)
    (hD : ∀ i t, readCost p (r i t) ≤ D)
    (hw : ∀ z, 2 * E * failures (fun i ↦
      ¬ (dyadic p T k).InWindows p (padding hn (σ i)) (a i (weight (z ∘ x i)))
        (r i (weight (z ∘ x i))) z) ≤ Fintype.card Ω)
    (hi : ∀ y, 2 * E * failures (fun j ↦ ¬ (P j).Correct y) ≤ Fintype.card Δ) :
    ∃ R : Ω × Δ → Table n (ZMod p),
      (∀ ω, (R ω).size ≤ s * 2 ^ ((Nat.log 2 T + 4101) * D)) ∧
      (∀ ω, (R ω).DegreeLE (d + D)) ∧
      ∀ z, E * failures (fun ω ↦ ¬ (R ω).Correct z) ≤ Fintype.card (Ω × Δ) := by
  choose R hsize hdeg he using (fun ω : Ω × Δ ↦ sample_table (p := p) hT hn
    (σ ω.1) (x ω.1) (a ω.1) (r ω.1) (P ω.2) (hd ω.2) (hD ω.1))
  refine ⟨R, fun ω ↦ (hsize ω).trans (Nat.mul_le_mul_right _ (hs ω.2)), hdeg, ?_⟩
  intro z
  refine failures_pair _ _ _ ?_ (hw z) (fun i ↦ hi (z ∘ x i))
  intro i j hb
  exact or_iff_not_imp_left.mpr fun hw' hj ↦ hb (he (i, j) z hj (not_not.mp hw'))

end Layout
end SparseCounting
