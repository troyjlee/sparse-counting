import SparseCounting.WalshShift
import SparseCounting.ResidueTest

/-!
# Concentration of intersection size on a uniform pair

The two inputs and their XOR are each uniform. A union bound on their
three sign sums suffices, without assuming joint independence.
-/

noncomputable section
open Finset
namespace SparseCounting
variable {r : ℕ}

theorem overlap_signs (x y : Bits r) :
    4 * (overlap x y : ℝ) - r = imbalance (bitShift x y) - imbalance x - imbalance y := by
  have hc : (ones (bitShift x y)).card + 2 * overlap x y = (ones x).card + (ones y).card := by
    unfold overlap ones
    simp only [card_filter, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have h (a b : Bool) :
        (if (a ^^ b) then 1 else 0 : ℕ) + 2*(if a && b then 1 else 0) =
          (if a then 1 else 0) + (if b then 1 else 0) := by
      cases a <;> cases b <;> decide
    exact h (x i) (y i)
  have he : ((ones (bitShift x y)).card : ℝ) + 2 * overlap x y =
      (ones x).card + ((ones y).card : ℝ) := by exact_mod_cast hc
  unfold imbalance
  linarith

theorem chance_shift (P : Bits r → Prop) :
    chance (fun xy : Bits r × Bits r ↦ P (bitShift xy.1 xy.2)) = chance P := by
  rw [chance_product (fun x y ↦ P (bitShift x y))]
  simp only [chance_equiv, avg_const]

def central (r : ℕ) (H : ℝ) : Finset (Fin (r+1)) :=
  univ.filter fun j ↦ |4 * (j.val : ℝ) - r| ≤ 40 * H

theorem overlap_tail {b : ℝ} (hr : 0 < r) (hb : 1 ≤ b) :
    chance (fun xy : Bits r × Bits r ↦
      weight (intersection xy.1 xy.2) ∉ central r (Real.sqrt (r*b))) ≤ (2 : ℝ)^(-b)/4 := by
  let H := Real.sqrt (r*b)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hH : 1 ≤ H := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hr' hb)
  have hsq : H^2 = r*b := Real.sq_sqrt (by positivity)
  let k := ⌈12*H⌉₊
  have hk : (k : ℝ) ≤ 13*H := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 12*H by linarith)
    unfold k
    linarith
  let P := fun z : Bits r ↦ (k : ℝ) ≤ |imbalance z|
  have hp : chance P ≤ (2 : ℝ)^(-b)/20 := by
    apply band_error hr hb
    right
    have ht := pow_le_pow_left₀ (by linarith : 0 ≤ 12*H) (Nat.le_ceil (12*H)) 2
    unfold k
    nlinarith
  let U := Bits r × Bits r
  let A (xy : U) := P xy.1
  let B (xy : U) := P xy.2
  let C (xy : U) := P (bitShift xy.1 xy.2)
  refine (chance_mono (Q := fun xy ↦ A xy ∨ B xy ∨ C xy) ?_).trans ?_
  · rintro ⟨x,y⟩ he
    by_contra! hh
    apply he
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change |4 * (overlap x y : ℝ) - r| ≤ 40*H
    rw [overlap_signs, abs_le]
    simp only [A,B,C,P,not_le,abs_lt] at hh
    constructor <;> linarith
  · refine (chance_union A _).trans ((add_le_add le_rfl (chance_union B C)).trans ?_)
    unfold A B C U
    rw [chance_fst, chance_snd, chance_shift]
    linarith [chance_nonneg P]

end SparseCounting
