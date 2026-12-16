import SparseCounting.Swap

/-!
# Domination for patterns on a slice

Remove a bit whose color is overrepresented after allowing one free copy
of each color. The factors telescope, including at the endpoint biases.
-/
noncomputable section
open Finset
namespace SparseCounting
variable {n : ℕ} [NeZero n]

theorem removal_color (z y : Bits n) {S : Finset (Fin n)} (hs : S.Nonempty) :
    ∃ i ∈ S, 1 + ((S.card : ℝ) - 2) * freq z (y i) ≤ tally S y (y i) := by
  by_cases h : S.card = 1
  · obtain ⟨i, hi⟩ := hs
    refine ⟨i, hi, ?_⟩
    have he : 1 ≤ tally S y (y i) :=
      (flag_true (show y i = y i from rfl)).symm.le.trans
        (single_le_sum (f := fun j ↦ flag (y j = y i)) (fun _ _ ↦ flag_nonneg _) hi)
    rw [h, Nat.cast_one]
    linarith [freq_nonneg z (y i)]
  have hc : (2 : ℝ) ≤ S.card := by
    have hpos := card_pos.mpr hs
    exact_mod_cast (show 2 ≤ S.card by omega)
  by_contra! hn
  have hlt (b : Bool) : tally S y b < 1 + ((S.card : ℝ) - 2) * freq z b := by
    by_cases he : ∃ i ∈ S, y i = b
    · obtain ⟨i, hi, rfl⟩ := he
      exact hn _ hi
    · have ht : tally S y b = 0 :=
        sum_eq_zero fun i hi ↦ flag_false fun e ↦ he ⟨i, hi, e⟩
      rw [ht]
      exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hc) (freq_nonneg _ _))
  have hsum := add_lt_add (hlt true) (hlt false)
  rw [tally_sum, add_add_add_comm, ← mul_add, freq_sum] at hsum
  linarith

/-- Multiplicative form of the density ratio. No division by a possibly
zero pattern probability occurs. -/
theorem permMass_bound (z y : Bits n) (S : Finset (Fin n)) :
    permMass z S y * ((n : ℝ) + 1 - S.card) ≤
      ((n : ℝ) + 1) * ∏ i ∈ S, freq z (y i) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp [permMass, chance, agrees, flag, avg_const]
    obtain ⟨i, hi, hcol⟩ := removal_color z y hs
    let U := S.erase i
    have hni : i ∉ U := notMem_erase _ _
    have hS : insert i U = S := insert_erase hi
    have hsize : (S.card : ℝ) = U.card + (1 : ℝ) := by
      rw [← hS, card_insert_of_notMem hni, Nat.cast_add, Nat.cast_one]
    have ht : tally S y (y i) = 1 + tally U y (y i) := by
      unfold tally
      rw [← hS, sum_insert hni, flag_true rfl]
    rw [ht, hsize] at hcol
    have hcost : n * freq z (y i) - tally U y (y i) ≤
        ((n : ℝ) + 1 - U.card) * freq z (y i) := by linarith
    have he := permMass_insert z y hni
    rw [hS] at he
    have hu := ih U (erase_ssubset hi)
    rw [hsize, show (n : ℝ) + 1 - (U.card + (1 : ℝ)) = n - (U.card : ℝ) by ring, he]
    calc
      _ ≤ permMass z U y * (((n : ℝ) + 1 - U.card) * freq z (y i)) :=
        mul_le_mul_of_nonneg_left hcost (chance_nonneg _)
      _ ≤ (((n : ℝ) + 1) * ∏ j ∈ U, freq z (y j)) * freq z (y i) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hu (freq_nonneg _ _)
      _ = _ := by
        rw [mul_assoc, mul_comm (∏ j ∈ U, freq z (y j)),
          ← prod_insert hni (f := fun j ↦ freq z (y j)), hS]

/-- On at most half of the coordinates, the permutation law is dominated
by twice the independent law. -/
theorem permMass_half (z y : Bits n) (S : Finset (Fin n)) (hs : 2 * S.card ≤ n) :
    permMass z S y ≤ 2 * ∏ i ∈ S, freq z (y i) := by
  have hc : 2 * (S.card : ℝ) ≤ n := by exact_mod_cast hs
  have hp : 0 ≤ permMass z S y := chance_nonneg _
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n + 1 by positivity)
  calc
    _ ≤ 2 * (permMass z S y * ((n : ℝ) + 1 - S.card)) := by nlinarith
    _ ≤ _ := (mul_le_mul_of_nonneg_left (permMass_bound z y S)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end SparseCounting
