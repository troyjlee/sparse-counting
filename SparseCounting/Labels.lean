import SparseCounting.Layout

/-!
# Number and labels of the stored integers

The label is the log-size of the most recent low split on the path from
a leaf. The path consisting entirely of high splits retains label zero.
-/

open Finset

namespace SparseCounting

namespace Plan

def label : (t : Plan) → ℕ → t.Slot → ℕ
  | .leaf, _, _ => 0
  | .node _ _ _ t, k, (false, j) => t.label (half k) j
  | .node _ _ _ _, k, (true, _) => k

def multiplicity (t : Plan) (k h : ℕ) : ℕ :=
  ∑ j : t.Slot, if t.label k j = h then 1 else 0

theorem node_width (K M : ℕ) (hM : 0 < M) (t : Plan) :
    Fintype.card (node K M hM t).Slot = 2 * Fintype.card t.Slot := by
  change Fintype.card (Bool × t.Slot) = _
  rw [Fintype.card_prod, Fintype.card_bool]

theorem node_multiplicity (K M : ℕ) (hM : 0 < M) (t : Plan) (k h : ℕ) :
    (node K M hM t).multiplicity k h =
      (if k = h then Fintype.card t.Slot else 0) + t.multiplicity (half k) h := by
  change (∑ j : Bool × t.Slot, if (node K M hM t).label k j = h then 1 else 0) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [label, multiplicity]
  congr 1
  by_cases he : k = h <;> simp [he]

end Plan

namespace Layout

variable {p : ℕ} [hp : Fact p.Prime]

/-- The offset in 2k - 2 absorbs rounding when an odd k is halved. -/
theorem width_bound (T k : ℕ) :
    Fintype.card (dyadic p T k).plan.Slot ≤ max 1 (2 * k - 2) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [dyadic]
    by_cases h : 1 < k ∧ T < 2 ^ k
    · rw [dite_eq_left h]
      refine (Plan.node_width (blocks k) (p ^ promotion p k) (Nat.pow_pos hp.out.pos)
        (dyadic p T (half k)).plan).le.trans ?_
      have he := ih (half k) (half_lt h.1)
      unfold half at he ⊢
      omega
    · rw [dite_eq_right h]
      change Fintype.card Unit ≤ _
      simp

/-- Exactly one slot has label zero. For h > 0 there are at most 2h
slots with label h, and a level above the root cannot occur. -/
theorem label_count (T k h : ℕ) :
    let c := (dyadic p T k).plan.multiplicity k h
    (h = 0 → c = 1) ∧ (0 < h → c ≤ 2 * h) ∧ (k < h → c = 0) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [dyadic]
    by_cases hk : 1 < k ∧ T < 2 ^ k
    · rw [dite_eq_left hk]
      simp only [split, Plan.node_multiplicity]
      have hl := half_lt hk.1
      have hc := ih (half k) hl
      have hw := width_bound (p := p) T (half k)
      by_cases he : k = h
      · rw [ite_eq_left he]
        omega
      · rw [ite_eq_right he]
        omega
    · rw [dite_eq_right hk]
      have he : (leaf k).plan.multiplicity k h = if 0 = h then 1 else 0 := by
        change (∑ _j : Unit, if 0 = h then (1 : ℕ) else 0) = _
        simp
      rw [he]
      split <;> omega

end Layout
end SparseCounting
