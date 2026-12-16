import SparseCounting.Budget
import SparseCounting.Split
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The dyadic layout

The layout records the plan as well as the map from a flat array into its leaves.
At log-size k the two dimensions of a split are 2^(k-h) and 2^h, where h = ⌈k/2⌉.
-/

open Finset

namespace SparseCounting

@[instance_reducible] def Plan.slotFintype : (t : Plan) → Fintype t.Slot
  | .leaf => inferInstanceAs (Fintype Unit)
  | .node _ _ _ t =>
    let _ := t.slotFintype
    inferInstanceAs (Fintype (Bool × t.Slot))

attribute [instance] Plan.slotFintype

def half (k : ℕ) : ℕ := (k + 1) / 2

def blocks (k : ℕ) : ℕ := 2 ^ (k - half k)

theorem half_lt {k : ℕ} (hk : 1 < k) : half k < k := by
  unfold half
  omega

theorem blocks_le (k : ℕ) : blocks k ≤ 2 ^ k :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

theorem blocks_mul (k : ℕ) : blocks k * 2 ^ half k = 2 ^ k := by
  have h : half k ≤ k := by unfold half; omega
  rw [blocks, ← pow_add, Nat.sub_add_cancel h]

def blockIndex (k : ℕ) : Fin (blocks k) × Fin (2 ^ half k) ≃ Fin (2 ^ k) :=
  finProdFinEquiv.trans (finCongr (blocks_mul k))

structure Layout (k : ℕ) where
  plan : Plan
  feed : (Fin (2 ^ k) → ℕ) → plan.Input

namespace Layout

def leaf (k : ℕ) : Layout k where
  plan := .leaf
  feed x := (∑ i, x i : ℕ)

def split (k M : ℕ) (hM : 0 < M) (child : Layout (half k)) : Layout k where
  plan := .node (blocks k) M hM child.plan
  feed x i := child.feed (fun j ↦ x (blockIndex k (i, j)))

/-- The first stopping condition is redundant for T ≥ 2. -/
def dyadic (p T k : ℕ) [hp : Fact p.Prime] : Layout k :=
  if _h : 1 < k ∧ T < 2 ^ k then
    split k (p ^ promotion p k) (Nat.pow_pos hp.out.pos) (dyadic p T (half k))
  else leaf k
termination_by k
decreasing_by exact half_lt _h.1

variable {p : ℕ} [hp : Fact p.Prime]

theorem dyadic_total (T k : ℕ) (x : Fin (2 ^ k) → ℕ) :
    (dyadic p T k).plan.total ((dyadic p T k).feed x) = ∑ i, x i := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [dyadic]
    by_cases h : 1 < k ∧ T < 2 ^ k
    · rw [dite_eq_left h]
      change (∑ i, (dyadic p T (half k)).plan.total
        ((dyadic p T (half k)).feed (fun j ↦ x (blockIndex k (i, j))))) = _
      simp_rw [ih (half k) (half_lt h.1)]
      rw [← Fintype.sum_prod_type (fun ij ↦ x (blockIndex k ij))]
      exact (blockIndex k).sum_comp x
    · rw [dite_eq_right h]
      rfl

theorem dyadic_decode (T k : ℕ) (x : Fin (2 ^ k) → ℕ) :
    (dyadic p T k).plan.decode
      ((dyadic p T k).plan.encode ((dyadic p T k).feed x)) = ∑ i, x i := by
  rw [Plan.decode_encode, dyadic_total]

end Layout

variable {p : ℕ} [hp : Fact p.Prime]

theorem high_bound (k : ℕ) (v : Fin (blocks k) → ℕ) (M : ℕ)
    (hv : ∀ i, v i ≤ p ^ (3 * half k)) :
    high M v ≤ p ^ (3 * k) := by
  have hb : blocks k ≤ p ^ (k - half k) := Nat.pow_le_pow_left hp.out.two_le _
  have h : half k ≤ k := by unfold half; omega
  unfold high
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Fin (blocks k), p ^ (3 * half k) :=
      Finset.sum_le_sum fun i _ ↦ (Nat.mul_div_le _ _).trans (hv i)
    _ = blocks k * p ^ (3 * half k) := by simp
    _ ≤ p ^ (k - half k) * p ^ (3 * half k) := Nat.mul_le_mul_right _ hb
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right hp.out.pos (by omega)

theorem low_bound (k : ℕ) (v : Fin (blocks k) → ℕ) :
    low (p ^ promotion p k) v ≤ p ^ (3 * k) := by
  have hm := Nat.pow_le_pow_right hp.out.pos (promotion_bounds hp.out.two_le k).1
  have hb := (blocks_le k).trans (Nat.pow_le_pow_left hp.out.two_le k)
  have hs : ∑ i, v i % p ^ promotion p k ≤ p ^ k * p ^ k := by
    calc
      _ ≤ ∑ _i : Fin (blocks k), p ^ k := Finset.sum_le_sum fun i _ ↦
        (Nat.mod_lt _ (Nat.pow_pos hp.out.pos)).le.trans hm
      _ = blocks k * p ^ k := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hb
  exact (Nat.mul_le_mul hm hs).trans_eq (by rw [← pow_add, ← pow_add]; congr 1; omega)

end SparseCounting
