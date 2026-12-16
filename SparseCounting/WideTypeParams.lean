import SparseCounting.WideTypeTree
import SparseCounting.WideWindowReach

/-!
# Admissible sizes for all nodes at once

The tree fixes both the denominator and the maximum arity.
All sufficiently large multiples of the denominator satisfy the hypotheses.
-/

noncomputable section
open Finset Real
namespace SparseCounting.Wide.Window.Tree

variable {s : Shape} (t : Tree s)

structure Valid (M u : ℕ) : Prop where
  hM : 1 < M
  hu : 0 < u
  hd : t.denom ∣ M
  ha : t.arity ≤ Digits.B M u

theorem valid_of_large {M u : ℕ} (hu : 0 < u) (hd : t.denom ∣ M)
    (hM : 1 < M) (ha : t.arity ≤ M) : t.Valid M u := by
  refine ⟨hM, hu, hd, ha.trans ?_⟩
  exact (pow_one M).symm.le.trans (Nat.pow_le_pow_right (by omega) hu)

include t in
theorem root_pos : 0 < s.dim .Z := by
  cases t with
  | leafX | leafY | leafZ => decide
  | fork e _ _ => exact (e.dim_pos .Z).1

theorem leaf_pos (j : t.Leaf) : 0 < (t.leafShape j).dim .Z := by
  rcases t.leaf_cases j with h | h | h <;> rw [h] <;> decide

theorem axis_le (u : ℕ) (j : t.Node) : t.axis u j ≤ u + 1 := by
  unfold axis
  split <;> omega

variable {t} {M u : ℕ}

theorem m_le (hd : t.denom ∣ M) (j : t.Node) : t.m M j ≤ M := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [m_cast hd]
  exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast t.reach_le_one j)

theorem leafM_le (hd : t.denom ∣ M) (j : t.Leaf) : t.leafM M j ≤ M := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [leafM_cast hd]
  exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast t.leafReach_le_one j)

namespace Valid

variable (g : t.Valid M u)
include g

theorem digits_le (j : t.Node) : t.digits M u j ≤ M :=
  Digits.word_digits_le (Nat.zero_lt_one.trans g.hM) (m_le g.hd j)
    (((t.step j).arity.le.trans (t.arity_le j)).trans g.ha) _

theorem grid_length (j : t.Node) :
    Digits.B M u + M ^ t.axis u j - 1 ≤ M^(2*u+2) :=
  Digits.length_bound g.hM (t.axis_le u j)

theorem grid_degree (j : t.Node) :
    t.digits M u j * (Digits.B M u - 1)^2 ≤ M^(2*u+2) :=
  Digits.degree_bound g.hM (g.digits_le j)

theorem volume_pos (j : t.Node) : 0 < t.volume M u j :=
  Digits.V_pos (Nat.zero_lt_one.trans g.hM) _ _ _

theorem grid_pos (j : t.Node) : 0 < t.grid M u j :=
  (g.volume_pos j).trans_le (Digits.legs_le g.hM g.hu _ _).2

theorem input_grid {j : t.Node} (he : (t.step j).shared ≠ .Z) :
    t.volume M u j ≤ t.grid M u j ∧ t.grid M u j ≤ 3 * t.volume M u j := by
  simp only [grid, volume, axis, ite_eq_right he]
  exact Digits.input_bounds g.hM g.hu (g.digits_le j)

theorem output_grid {j : t.Node} (he : (t.step j).shared = .Z) :
    t.h M j ≤ t.grid M u j ∧ t.grid M u j ≤ 3 * (Digits.B M u * t.h M j) := by
  simp only [grid, axis, ite_eq_left he]
  exact Digits.output_bounds g.hM g.hu (h_pos g.hd j) (g.digits_le j)

end Valid
end SparseCounting.Wide.Window.Tree
