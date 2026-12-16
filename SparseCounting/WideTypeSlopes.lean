import SparseCounting.WideTypeArea

/-!
# Exact area bounds and growth rates for a fixed tree

These are the estimates in (3) and (4). The hypotheses are finite:
a multiple of the denominator, M ≥ 2, u ≥ 1, and an arity bound.
The error exponent depends only on the tree and u.
-/

noncomputable section
open Finset Real
namespace SparseCounting.Wide.Window.Tree

variable {s : Shape} {t : Tree s} {M u : ℕ}

private theorem sum_allowance (t : Tree s) (M u : ℕ) :
    ∑ _j : t.Node, t.allowance M u = t.error u * log ((M : ℝ) + 1) := by
  rw [sum_const, card_univ, nsmul_eq_mul, allowance, error, Nat.cast_mul, mul_assoc]

private theorem total_error {x : t.Node → ℝ} (hx : ∀ j, |x j| ≤ t.allowance M u) :
    |∑ j, x j| ≤ t.error u * log ((M : ℝ) + 1) :=
  (abs_sum_le_sum_abs x univ).trans
    ((sum_le_sum fun j _ ↦ hx j).trans_eq (sum_allowance t M u))

namespace Valid

variable (g : t.Valid M u)
include g

/-- All of the error in the area is the sum of nonnegative local losses. -/
theorem area_identity :
    log (t.Q M u) + log (t.E M) - (log (t.H M) + log (t.F M u)) =
      ∑ j, t.loss M u j := by
  rw [g.log_Q, log_E, g.log_H, g.log_F]
  rw [add_assoc, ← sum_add_distrib, add_left_comm (∑ j, log (t.h M j)),
    ← sum_add_distrib, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold loss
  split <;> ring

theorem side_identity :
    log (t.F M u) - log (t.E M) - M * t.sideRate u = ∑ j, t.shiftIn M u j := by
  rw [g.log_F, log_E, sideRate, hIn, div_eq_mul_inv, mul_add,
    sum_mul, mul_sum, add_sub_assoc, add_sub_add_left_eq_sub,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold shiftIn
  rw [m_cast g.hd]
  split <;> ring

theorem width_identity :
    log (t.J M u) - log (t.I M) - M * t.widthRate u = 2 * ∑ j, t.shiftOut M u j := by
  rw [J, I, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow, g.log_W, log_Ez,
    widthRate, hOut, t.score_eq, div_eq_mul_inv, sum_mul]
  norm_num only [Nat.cast_ofNat]
  rw [← mul_sub, mul_left_comm (M : ℝ), ← mul_sub, ← sum_sub_distrib, ← sum_sub_distrib,
    mul_sum, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  unfold shiftOut Step.charge
  rw [m_cast g.hd]
  split <;> ring

theorem log_area_bounds :
    0 ≤ log (t.Q M u) + log (t.E M) - (log (t.H M) + log (t.F M u)) ∧
    log (t.Q M u) + log (t.E M) - (log (t.H M) + log (t.F M u)) ≤
      t.error u * log ((M : ℝ) + 1) := by
  rw [g.area_identity]
  exact ⟨sum_nonneg (fun j _ ↦ (g.loss_bounds j).1),
    (sum_le_sum (fun j _ ↦ (g.loss_bounds j).2)).trans_eq (sum_allowance t M u)⟩

/-- The ratio QE/(HF) lies between 1 and a fixed polynomial in M. -/
theorem area_bounds :
    t.H M * t.F M u ≤ t.Q M u * t.E M ∧
    t.Q M u * t.E M ≤ (M+1)^(t.error u) * (t.H M * t.F M u) := by
  have hh : (0 : ℝ) < t.H M := by exact_mod_cast g.H_pos
  have hf : (0 : ℝ) < t.F M u := by exact_mod_cast g.F_pos
  have hq : (0 : ℝ) < t.Q M u := by exact_mod_cast g.Q_pos
  have he : (0 : ℝ) < t.E M := by exact_mod_cast t.E_pos M
  obtain ⟨hl, hu⟩ := g.log_area_bounds
  rw [← log_mul hq.ne' he.ne', ← log_mul hh.ne' hf.ne', sub_nonneg,
    log_le_log_iff (mul_pos hh hf) (mul_pos hq he)] at hl
  rw [← log_mul hq.ne' he.ne', ← log_mul hh.ne' hf.ne', sub_le_iff_le_add,
    ← log_pow, ← log_mul (by positivity) (mul_pos hh hf).ne',
    log_le_log_iff (mul_pos hq he) (by positivity)] at hu
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

/-- Logarithm of the side multiplier before integral rounding. -/
theorem side_bounds :
    |log (t.F M u) - log (t.E M) - M * t.sideRate u| ≤
      t.error u * log ((M : ℝ) + 1) := by
  rw [g.side_identity]
  exact total_error g.shiftIn_bound

/-- Logarithm of the width multiplier before integral rounding. -/
theorem width_bounds :
    |log (t.J M u) - log (t.I M) - M * t.widthRate u| ≤
      2 * (t.error u * log ((M : ℝ) + 1)) := by
  rw [g.width_identity, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (total_error g.shiftOut_bound) (by norm_num)

end Valid
end SparseCounting.Wide.Window.Tree
