import SparseCounting.Affinity

/-!
# Likelihood increases toward the empirical bias

Compare the two product probabilities of a word directly, by bounding
each likelihood ratio by the exponential of its deviation from one.
-/

noncomputable section
open Finset
namespace SparseCounting

variable {n m d : ℕ} [NeZero n] [NeZero m] [NeZero d]

theorem freq_other (z : Bits n) {a b : Bool} (ha : a ≠ b) :
    freq z a = 1 - freq z b := by
  cases a <;> cases b <;> first | contradiction | linarith [freq_sum z]

theorem freq_lt_one (y : Bits d) (i : Fin d) {b : Bool} (hi : y i ≠ b) :
    freq y b < 1 := by
  have h : 1 ≤ tally univ y (y i) := by
    unfold tally
    exact (flag_true (rfl : y i = y i)).symm.le.trans
      (single_le_sum (f := fun j ↦ flag (y j = y i)) (fun _ _ ↦ flag_nonneg _) (mem_univ i))
  rw [tally_univ, freq_other y hi] at h
  by_contra! he
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d)
    (sub_nonpos.mpr he))) (zero_lt_one.trans_le h)

theorem bit_likelihood_bound (z : Bits n) (w : Bits m) (a b : Bool)
    (h : freq z b ≤ freq w b) (hi : a ≠ b → freq w b < 1) :
    freq z a ≤ freq w a * Real.exp
      ((freq z b - freq w b) / (freq w b * (1 - freq w b)) * (flag (a = b) - freq w b)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (freq_nonneg _ _))
  rcases (freq_nonneg w b).eq_or_lt with hq | hq
  · have hp := le_antisymm (h.trans_eq hq.symm) (freq_nonneg z b)
    by_cases he : a = b
    · subst a
      simp [hp, ← hq]
    · simp [freq_other z he, freq_other w he, hp, ← hq]
  rcases (freq_le w b).eq_or_lt with hu | hu
  · have he : a = b := by_contra fun hn ↦ (hi hn).ne hu
    subst a
    simpa [hu] using h.trans_eq hu
  have hc := sub_pos.mpr hu
  apply le_of_eq
  by_cases he : a = b
  · rw [flag_true he, he]
    field_simp
    ring
  · rw [flag_false he, freq_other z he, freq_other w he]
    field_simp
    ring

/-- The candidate bias lies between the original bias and the word's bias,
in the direction of the bit `b`. No positive-mass assumption is needed. -/
theorem likelihood_mono (z : Bits n) (w : Bits m) (y : Bits d) (b : Bool)
    (hp : freq z b ≤ freq w b) (hq : freq w b ≤ freq y b) :
    likelihood z y ≤ likelihood w y := by
  let c := (freq z b - freq w b) / (freq w b * (1 - freq w b))
  let f (i : Fin d) := c * (flag (y i = b) - freq w b)
  have hc : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp)
    (mul_nonneg (freq_nonneg w b) (sub_nonneg.mpr (freq_le w b)))
  have hf : ∑ i, f i ≤ 0 := by
    unfold f
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply mul_nonpos_of_nonpos_of_nonneg hc
    change 0 ≤ tally univ y b - _
    rw [tally_univ]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg d))
  calc
    _ ≤ ∏ i, (freq w (y i) * Real.exp (f i)) :=
      prod_le_prod₀ (fun _ _ ↦ freq_nonneg _ _) fun i _ ↦
        bit_likelihood_bound z w (y i) b hp (fun hi ↦ hq.trans_lt (freq_lt_one y i hi))
    _ = likelihood w y * Real.exp (∑ i, f i) := by rw [prod_mul_distrib, Real.exp_sum]; rfl
    _ ≤ _ := mul_le_of_le_one_right (likelihood_nonneg _ _) (Real.exp_le_one_iff.mpr hf)

end SparseCounting
