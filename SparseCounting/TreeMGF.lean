import SparseCounting.BlockMGF

/-!
# Subgaussian scales of all the entries and partial sums

An independent input consists of measurable zero-one variables. Their
marginals may differ and some positions may be identically zero.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset

namespace SparseCounting.Layout

variable {k : ℕ}

/-- Read a stored value on a flat array of naturals. -/
def entry (A : Layout k) (j : A.plan.Slot) (x : Fin (2 ^ k) → ℕ) : ℕ :=
  A.plan.encode (A.feed x) j

/-- The part of one split output contributed by a specified set of blocks. -/
def blockSum (A : Layout (half k)) (M : ℕ) (b : Bool) (j : A.plan.Slot)
    (S : Finset (Fin (blocks k))) (x : Fin (2 ^ k) → ℕ) : ℕ :=
  ∑ i ∈ S, contribution M b (A.entry j (fun r ↦ x (blockIndex k (i, r))))

theorem split_entry (A : Layout (half k)) (M : ℕ) (hM : 0 < M) (b : Bool)
    (j : A.plan.Slot) (x : Fin (2 ^ k) → ℕ) :
    (split k M hM A).entry (b, j) x = A.blockSum (k := k) M b j univ x := by
  cases b <;> simp only [entry, split, Plan.encode, high, low, blockSum, contribution,
    Bool.false_eq_true, ↓reduceIte, Finset.mul_sum]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def HasScales (μ : Measure Ω) (A : Layout k) : Prop :=
  ∀ (X : Fin (2 ^ k) → Ω → ℕ), (∀ i, Measurable (X i)) → iIndepFun X μ →
    (∀ i ω, X i ω ≤ 1) → ∀ j : A.plan.Slot,
      CenteredMGF μ (fun ω ↦ (A.entry j (fun i ↦ X i ω) : ℝ)) (A.plan.sigma k j)

variable [IsProbabilityMeasure μ]

theorem leaf_scales (k : ℕ) : HasScales μ (leaf k) := by
  intro X hm hi hb j
  have h := bit_sum_mgf X hm hi hb
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- In fact the sharper factor √|S| works in place of √K. -/
theorem partial_scales {A : Layout (half k)} (ha : HasScales μ A) {M : ℕ} (hM : 0 < M)
    (X : Fin (2 ^ k) → Ω → ℕ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hb : ∀ i ω, X i ω ≤ 1) (b : Bool) (j : A.plan.Slot) (S : Finset (Fin (blocks k))) :
    CenteredMGF μ (fun ω ↦ (A.blockSum M b j S (fun i ↦ X i ω) : ℝ))
      (Real.sqrt S.card * blockScale M b (A.plan.sigma (half k) j)) := by
  let Z (a : Fin (blocks k) × Fin (2 ^ half k)) := X (blockIndex k a)
  have hZ : iIndepFun Z μ := hi.precomp (blockIndex k).injective
  have hmZ (a) : Measurable (Z a) := hm _
  let F (_i : Fin (blocks k)) (x : Fin (2 ^ half k) → ℕ) : ℝ := contribution M b (A.entry j x)
  let f (i : Fin (blocks k)) (ω : Ω) := F i (fun r ↦ Z (i, r) ω)
  have hf (i) : CenteredMGF μ (f i) (blockScale M b (A.plan.sigma (half k) j)) := by
    let Y (r : Fin (2 ^ half k)) := Z (i, r)
    have hy := ha Y (fun _ ↦ hm _) (hZ.precomp (Prod.mk_right_injective i))
      (fun _ _ ↦ hb _ _) j
    have hyv : Measurable (fun ω ↦ A.entry j (fun r ↦ Y r ω)) :=
      (measurable_of_countable (A.entry j)).comp
        (Measurable.of_eval (f := fun ω r ↦ Y r ω) (fun _ ↦ hm _))
    exact contribution_mgf hM b _ hyv (A.plan.sigma_nonneg (half k) j) hy
  have ht := CenteredMGF.partial_sum S f (row_indep Z hmZ hZ F) hf
  refine ht.congr ?_
  intro ω
  unfold blockSum
  rw [Nat.cast_sum]

/-- A common scale for all partial sums, including the empty one. -/
theorem partial_mgf {A : Layout (half k)} (ha : HasScales μ A) {M : ℕ} (hM : 0 < M)
    (X : Fin (2 ^ k) → Ω → ℕ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hb : ∀ i ω, X i ω ≤ 1) (b : Bool) (j : A.plan.Slot) (S : Finset (Fin (blocks k))) :
    CenteredMGF μ (fun ω ↦ (A.blockSum M b j S (fun i ↦ X i ω) : ℝ))
      ((split k M hM A).plan.sigma k (b, j)) := by
  have hp := blockScale_nonneg M b (A.plan.sigma_nonneg (half k) j)
  refine (partial_scales ha hM X hm hi hb b j S).mono
    (mul_nonneg (Real.sqrt_nonneg _) hp) ?_
  refine le_trans ?_ (A.plan.node_sigma (blocks k) M hM k b j).symm.le
  apply mul_le_mul_of_nonneg_right _ hp
  apply Real.sqrt_le_sqrt
  exact_mod_cast (show S.card ≤ blocks k by simpa using card_le_univ S)

theorem split_scales {A : Layout (half k)} (ha : HasScales μ A) {M : ℕ} (hM : 0 < M) :
    HasScales μ (split k M hM A) := by
  intro X hm hi hb j
  change Bool × A.plan.Slot at j
  obtain ⟨b, j⟩ := j
  refine (partial_mgf ha hM X hm hi hb b j univ).congr ?_
  intro ω
  rw [split_entry]

/-- The scale does not depend on the Bernoulli parameter. -/
theorem dyadic_scales (p T k : ℕ) [hp : Fact p.Prime] : HasScales μ (dyadic p T k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [dyadic]
    by_cases h : 1 < k ∧ T < 2 ^ k
    · rw [dite_eq_left h]
      exact split_scales (ih _ (half_lt h.1)) (Nat.pow_pos hp.out.pos)
    · rw [dite_eq_right h]
      exact leaf_scales k

end SparseCounting.Layout
