import SparseCounting.ShortParity

/-!
# Deterministic binary projections for a family of subcubes

Dropping one bit of capacity suffices to cover at least half the
family. Applying the construction twice accommodates complementary
subcubes and still retains at least a quarter of the original rows.
-/

noncomputable section
open Finset
namespace SparseCounting.Short

variable {m : ℕ} {ι : Type} (D : Finset ι) (T : ι → Finset (Fin m))

def greedy : (r : ℕ) → Rows m r
  | 0 => Fin.elim0
  | r+1 => let P := greedy r; prepend (best D T P) P

theorem greedy_cost {k : ℕ} (h : ∀ i ∈ D, #(T i) = k) (r : ℕ) :
    2^r * potential D T (greedy D T r) ≤ #D * (2^k + 2^r) := by
  induction r with
  | zero =>
    have ht (i) (hi : i ∈ D) : #(ker (greedy D T 0) (T i)) ≤ 2^k :=
      (card_filter_le _ _).trans_eq (by rw [cube_card, h i hi])
    rw [pow_zero,one_mul]
    exact (sum_le_sum ht).trans (by simp; exact Nat.mul_le_mul_left _ (by omega))
  | succ r ih =>
    rw [greedy, pow_succ, mul_assoc]
    refine (Nat.mul_le_mul_left _ (best_bound _ _ _)).trans ?_
    rw [mul_add]
    nlinarith

open scoped Classical in
def retained (r : ℕ) := D.filter (fun i ↦ Covers (greedy D T r) (T i))

theorem retained_half {r : ℕ} (h : ∀ i ∈ D, #(T i) = r+1) :
    #D ≤ 2 * #(retained D T r) := by
  classical
  let P := greedy D T r
  have hu : potential D T P ≤ 3 * #D := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
    refine (greedy_cost D T h r).trans_eq ?_
    rw [pow_succ]; ring
  have hl (i) (hi : i ∈ D) :
      4 ≤ #(ker P (T i)) + 2 * (if Covers P (T i) then 1 else 0) := by
    by_cases hc : Covers P (T i)
    · have hk := kernel_cost P (T i)
      rw [h i hi, pow_succ] at hk
      rw [ite_eq_left hc]
      have := Nat.le_of_mul_le_mul_left hk (Nat.two_pow_pos r)
      omega
    · have hk := missing_cost P (T i) hc
      rw [h i hi, pow_succ, mul_left_comm] at hk
      rw [ite_eq_right hc]
      have := Nat.le_of_mul_le_mul_left hk (Nat.two_pow_pos r)
      omega
  have hh := sum_le_sum hl
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_boole] at hh
  change #D * 4 ≤ potential D T P + 2 * #(retained D T r) at hh
  omega

end SparseCounting.Short
