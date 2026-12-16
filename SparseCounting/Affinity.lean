import SparseCounting.BitLaw

/-!
# Bernoulli affinity and sampling with replacement

The affinity is the sum of the geometric means of corresponding atom masses.
It tensorizes exactly. A canonical sample with the prescribed count lets us
index product laws by counts, including the two endpoint counts.
-/

noncomputable section
open Finset

namespace SparseCounting

variable {n m d : ℕ}

def affinity (z : Bits n) (w : Bits m) : ℝ :=
  ∑ b : Bool, Real.sqrt (freq z b * freq w b)

theorem affinity_nonneg (z : Bits n) (w : Bits m) : 0 ≤ affinity z w :=
  sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

theorem affinity_pow (z : Bits n) (w : Bits m) (d : ℕ) :
    affinity z w ^ d = ∑ y : Bits d, Real.sqrt (likelihood z y * likelihood w y) := by
  calc
    _ = ∏ _i : Fin d, affinity z w := by simp
    _ = _ := by
      unfold affinity
      rw [Fintype.prod_sum (κ := fun _ : Fin d ↦ Bool)]
      apply sum_congr rfl
      intro y _
      unfold likelihood
      rw [← prod_mul_distrib, Real.sqrt_prod _ (fun i _ ↦
        mul_nonneg (freq_nonneg z (y i)) (freq_nonneg w (y i)))]

theorem sample_atom (z : Bits n) (y : Bits m) :
    chance (fun x : Fin m → Fin n ↦ z ∘ x = y) = likelihood z y := by
  unfold likelihood freq chance avg
  rw [prod_div_distrib, Fintype.prod_sum (κ := fun _ : Fin m ↦ Fin n),
    prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
  congr 1
  apply sum_congr rfl
  intro x _
  change flag (z ∘ x = y) = ∏ i, flag (z (x i) = y i)
  by_cases h : z ∘ x = y
  · subst y
    simp [flag]
  · rw [flag_false h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    symm
    apply prod_eq_zero (mem_univ i)
    exact flag_false hi

theorem sample_event (z : Bits n) (P : Bits m → Prop) :
    chance (fun x : Fin m → Fin n ↦ P (z ∘ x)) = ∑ y, likelihood z y * flag (P y) := by
  rw [chance_comp (fun x : Fin m → Fin n ↦ z ∘ x) P]
  simp_rw [sample_atom]

def sampleWord (t : Fin (m+1)) : Bits m := fun i ↦ decide (i.val < t.val)

theorem weight_sampleWord (t : Fin (m+1)) : weight (sampleWord t) = t := by
  apply Fin.ext
  change #{i : Fin m | sampleWord t i = true} = t.val
  rw [← card_range t.val]
  refine card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
  · simp [sampleWord]
  · exact fun _ _ _ _ h ↦ Fin.ext h
  · intro i hi
    have hi' := mem_range.mp hi
    exact ⟨⟨i, by omega⟩, by simp [sampleWord, hi'], rfl⟩

variable [NeZero m]

theorem freq_weight (y : Bits m) : m * freq y true = (weight y).val := by
  rw [← tally_univ]
  have he (i : Fin m) : flag (y i = true) = if y i = true then 1 else 0 := by
    cases y i <;> simp [flag]
  simp [tally, he, sum_boole, weight]

theorem freq_sampleWord (y : Bits m) : freq (sampleWord (weight y)) = freq y := by
  have h : freq (sampleWord (weight y)) true = freq y true := by
    apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne m : (m : ℝ) ≠ 0)
    rw [freq_weight, freq_weight, weight_sampleWord]
  funext b
  cases b
  · linarith [freq_sum (sampleWord (weight y)), freq_sum y]
  · exact h

theorem affinity_sampleWord (z : Bits n) (y : Bits m) :
    affinity z (sampleWord (weight y)) = affinity z y := by
  rw [affinity, freq_sampleWord]
  rfl

end SparseCounting
