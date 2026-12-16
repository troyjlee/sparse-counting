import SparseCounting.ScaleSum

/-!
# Lemma 4 on the dyadic layout
-/

noncomputable section
open Finset

namespace SparseCounting.Layout

variable {p : ℕ} [hp : Fact p.Prime]

/-- The distinguished slot always carries at least the leaf contribution. -/
theorem main_lower (T k : ℕ) :
    let t := (dyadic p T k).plan
    rootSize k ≤ t.sigma k t.mainSlot := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [dyadic]
    by_cases h : 1 < k ∧ T < 2 ^ k
    · rw [dite_eq_left h]
      simp only [split, Plan.mainSlot, Plan.sigma]
      rw [← rootSize_split k]
      exact mul_le_mul_of_nonneg_left ((ih _ (half_lt h.1)).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _))) (Real.sqrt_nonneg _)
    · rw [dite_eq_right h]
      exact le_rfl

/-- Pay for a split once. The inherited contribution is unchanged after
normalizing by the square root of the current length. -/
theorem mass_step (T k : ℕ) (hk : 1 < k) (ht : T < 2 ^ k) (B : ℝ)
    (ih : root16 T * ((dyadic p T (half k)).plan.mass (half k) - rootSize (half k)) ≤
      rootSize (half k) * B) :
    root16 T * ((dyadic p T k).plan.mass k - rootSize k) ≤
      rootSize k * (B + scaleTerm p k) := by
  let t := (dyadic p T (half k)).plan
  let M := p ^ promotion p k
  let X := (Fintype.card t.Slot : ℝ) * ((M : ℝ) + (M : ℝ)^2) * (k + 1)
  have hw : Fintype.card t.Slot ≤ k + 1 := by
    refine (width_bound (p := p) T (half k)).trans ?_
    unfold half
    omega
  have hx : root16 T * X ≤ rootSize (half k) * scaleTerm p k :=
    scale_increase hp.out.two_le hk ht hw
  have hn : (dyadic p T k).plan.mass k ≤
      Real.sqrt (blocks k) * (t.mass (half k) + X) := by
    rw [dyadic, dite_eq_left (And.intro hk ht)]
    exact t.node_mass k (blocks k) M (Nat.pow_pos hp.out.pos)
  rw [← rootSize_split k]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub hn le_rfl) (root16_nonneg T)).trans ?_
  calc
    _ = Real.sqrt (blocks k) * (root16 T * (t.mass (half k) - rootSize (half k)) +
        root16 T * X) := by ring
    _ ≤ Real.sqrt (blocks k) * (rootSize (half k) * B +
        rootSize (half k) * scaleTerm p k) :=
      mul_le_mul_of_nonneg_left (add_le_add ih hx) (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem mass_partial (T k : ℕ) :
    root16 T * ((dyadic p T k).plan.mass k - rootSize k) ≤
      rootSize k * ∑ i ∈ range (k + 1), scaleTerm p i := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : 1 < k ∧ T < 2 ^ k
    · rw [sum_range_succ]
      apply mass_step T k h.1 h.2
      refine (ih _ (half_lt h.1)).trans (mul_le_mul_of_nonneg_left ?_ (rootSize_pos _).le)
      exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono (half_lt h.1))
        (fun i _ _ ↦ scaleTerm_nonneg p i)
    · rw [dyadic, dite_eq_right h]
      have hm : (leaf k).plan.mass k = rootSize k := by
        let _ : Unique (leaf k).plan.Slot := inferInstanceAs (Unique Unit)
        unfold Plan.mass
        rw [Fintype.sum_unique]
        simp [leaf, Plan.sigma, Plan.labelWeight, Plan.label]
      rw [hm, sub_self, mul_zero]
      exact mul_nonneg (rootSize_pos _).le (Finset.sum_nonneg (fun i _ ↦ scaleTerm_nonneg p i))

theorem mass_excess (T k : ℕ) :
    root16 T * ((dyadic p T k).plan.mass k - rootSize k) ≤ scaleConstant p * rootSize k := by
  refine (mass_partial T k).trans ?_
  rw [mul_comm (scaleConstant p)]
  exact mul_le_mul_of_nonneg_left ((scaleTerm_summable p).sum_le_tsum _
    (fun i _ ↦ scaleTerm_nonneg p i)) (rootSize_pos k).le

theorem mass_bound {T : ℕ} (hT : 1 ≤ T) (k : ℕ) :
    (dyadic p T k).plan.mass k ≤ (1 + scaleConstant p) * rootSize k := by
  have hl : rootSize k ≤ (dyadic p T k).plan.mass k := by
    rw [Plan.mass_eq]
    exact (main_lower T k).trans (le_add_of_nonneg_right (Plan.sideMass_nonneg _ _))
  have h := (le_mul_of_one_le_left (sub_nonneg.mpr hl) (root16_ge_one hT)).trans
    (mass_excess T k)
  linarith

/-- Lemma 4. The constant depends on p alone. The two estimates hold
simultaneously for every integer cutoff T ≥ 1 and every N = 2^k. -/
theorem scale_bounds {T : ℕ} (hT : 1 ≤ T) (k : ℕ) :
    let t := (dyadic p T k).plan
    t.sigma k t.mainSlot ≤ (1 + scaleConstant p) * rootSize k ∧
    t.sideMass k ≤ scaleConstant p * rootSize k / root16 T := by
  let t := (dyadic p T k).plan
  have hm := mass_bound (p := p) hT k
  have hs := mass_excess (p := p) T k
  rw [Plan.mass_eq] at hm hs
  constructor
  · exact (le_add_of_nonneg_right (t.sideMass_nonneg k)).trans hm
  · apply (le_div_iff₀ (zero_lt_one.trans_le (root16_ge_one hT))).mpr
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left ?_ (root16_nonneg T)).trans hs
    linarith [main_lower (p := p) T k]

end SparseCounting.Layout
