import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# A uniform, integral log-sparsity budget

The charge at scale 2^k counts selections using integer division. In particular
no rounding cost is incurred when the selected order is below the scale.
-/

open Finset

namespace SparseCounting

/-- The least m for which (p^m)^16 covers the node size. -/
def promotion (p k : ℕ) : ℕ := Nat.clog (p ^ 16) (2 ^ k)

theorem promotion_bounds {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    promotion p k ≤ k ∧ 2 ^ (k / 16) ≤ p ^ promotion p k := by
  have h : 1 < p ^ 16 := Nat.one_lt_pow (by decide) hp
  constructor
  · exact (Nat.clog_le_iff_le_pow h).mpr (Nat.pow_le_pow_left h k)
  · apply (Nat.pow_le_pow_iff_left (by decide : 16 ≠ 0)).mp
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (promotion p k), pow_mul p 16]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self k 16)).trans
      (Nat.le_pow_clog h _)

/-- The K blocks supply at most K * r digit factors. -/
theorem factor_count {K r k : ℕ} (hK : K ≤ 2 ^ k) (hr : r ≤ 3 * k + 1) :
    K * r + 1 ≤ 2 ^ (2 * k + 3) := by
  have hr' : r ≤ 2 ^ (k + 2) := by
    rw [pow_add]
    have h : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  have h := Nat.mul_le_mul hK hr'
  rw [← pow_add, show k + (k + 2) = 2 * k + 2 by omega] at h
  have hpos : 0 < 2 ^ (2 * k + 2) := Nat.pow_pos (by decide)
  rw [show 2 * k + 3 = 2 * k + 2 + 1 by omega, pow_succ]
  omega

def charge (w i : ℕ) : ℕ := 4 * (i + 1) * (w / 2 ^ (i / 16))

def budget (T k w : ℕ) : ℕ :=
  (Nat.log 2 T + 2) * w + ∑ i ∈ range (k + 1), charge w i

theorem budget_superadd (T k a b : ℕ) :
    budget T k a + budget T k b ≤ budget T k (a + b) := by
  unfold budget
  rw [add_add_add_comm, Nat.mul_add, ← Finset.sum_add_distrib]
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  unfold charge
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ Nat.div_add_div_le_add_div

/-- Every split can pay its extra (2k+4) bits per selected order once. -/
theorem budget_step {h k M : ℕ} (hh : h < k) (hM : 2 ^ (k / 16) ≤ M) (T w : ℕ) :
    budget T h w + (2 * k + 3 + 1) * (w / M) ≤ budget T k w := by
  unfold budget
  rw [Finset.sum_range_succ (charge w) k, ← Nat.add_assoc]
  apply Nat.add_le_add
  · exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
      (range_mono hh) (fun _ _ _ ↦ Nat.zero_le _)) _
  · exact Nat.mul_le_mul (by omega : 2 * k + 3 + 1 ≤ 4 * (k + 1))
      (Nat.div_le_div_left hM (Nat.pow_pos (by decide)))

/-- Sixteen consecutive scales have a common denominator. -/
theorem block_charge (w j : ℕ) :
    ∑ i ∈ range 16, charge w (16 * j + i) ≤ 1024 * (j + 1) * (w / 2 ^ j) := by
  calc
    _ ≤ ∑ _i ∈ range 16, 64 * (j + 1) * (w / 2 ^ j) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      unfold charge
      rw [show (16 * j + i) / 16 = j by omega]
      exact Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [sum_const, card_range, Nat.nsmul_eq_mul]; ring

/-- The second summand reserves the cost of all future blocks. Keeping this
term in the induction avoids analytic series and any ceiling errors. -/
theorem charge_reserve (w j : ℕ) :
    (∑ i ∈ range (16 * j), charge w i) + 2048 * (j + 2) * (w / 2 ^ j) ≤ 4096 * w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Nat.add_assoc, pow_succ, ← Nat.div_div_eq_div_mul]
    refine le_trans (Nat.add_le_add_left ?_ _) ih
    have h := Nat.mul_le_mul_left (1024 * (j + 3)) (Nat.mul_div_le (w / 2 ^ j) 2)
    calc
      _ ≤ 1024 * (j + 1) * (w / 2 ^ j) +
          1024 * (j + 3) * (2 * (w / 2 ^ j / 2)) := by
        apply Nat.add_le_add (block_charge w j)
        exact le_of_eq (by ring)
      _ ≤ 1024 * (j + 1) * (w / 2 ^ j) + 1024 * (j + 3) * (w / 2 ^ j) :=
        Nat.add_le_add_left h _
      _ = _ := by ring

theorem budget_le (T k w : ℕ) :
    budget T k w ≤ (Nat.log 2 T + 4098) * w := by
  have h := charge_reserve w (k + 1)
  have hs : (∑ i ∈ range (k + 1), charge w i) ≤ 4096 * w := by
    apply le_trans _ ((Nat.le_add_right _ _).trans h)
    exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun _ _ _ ↦ Nat.zero_le _)
  exact (Nat.add_le_add_left hs ((Nat.log 2 T + 2) * w)).trans_eq (by ring)

end SparseCounting
