import SparseCounting.PermutationTail

/-!
# Simultaneous permutation bound and total error

The label multiplicities cost at most a factor two after exponential
weighting. Both parts of the error fit the integer budget of `Covers`.
-/

noncomputable section
open Finset
namespace SparseCounting

theorem exp_neg_seven : Real.exp (-7) ≤ 1 / 128 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hh := pow_le_pow_left₀ (by norm_num) h 7
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hh

theorem error_budget {A : ℝ} (ha : 1 ≤ A) :
    2 * (2 : ℝ)^A * (32 * Real.exp (-8 * A) + 2 * Real.exp (-8 * A)) ≤ 1 := by
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have he : Real.exp (Real.log 2 * A + -8 * A) ≤ Real.exp (-7) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [Real.exp_add] at he
  linarith [exp_neg_seven]

namespace Layout
variable {p : ℕ} [hp : Fact p.Prime]

theorem label_exponential (T k h : ℕ) :
    (dyadic p T k).plan.multiplicity k h ≤ 2 ^ h := by
  have hc := label_count (p := p) T k h
  cases h with
  | zero => exact (hc.1 rfl).le
  | succ i =>
    refine (hc.2.1 (by omega)).trans ?_
    rw [pow_succ, mul_comm 2]
    exact Nat.mul_le_mul_right 2 Nat.lt_two_pow_self

theorem label_sum (T k : ℕ) :
    let t := (dyadic p T k).plan
    ∑ j, Real.exp (-8) ^ t.label k j ≤ 2 := by
  intro t
  have hmap : ∀ j ∈ univ, t.label k j ∈ range (k+1) :=
    fun j _ ↦ mem_range.mpr (Nat.lt_succ_of_le (t.label_le k j))
  rw [← sum_fiberwise_of_maps_to hmap]
  refine le_trans (sum_le_sum ?_) (sum_geometric_two_le (k+1))
  intro h _
  have hc : #{j | t.label k j = h} ≤ 2 ^ h := by
    simpa [Plan.multiplicity, sum_boole, t] using label_exponential (p := p) T k h
  calc
    _ = ∑ _j ∈ univ.filter (fun j ↦ t.label k j = h), Real.exp (-8)^h :=
      sum_congr rfl fun j hj ↦ by rw [(mem_filter.mp hj).2]
    _ = (#{j | t.label k j = h} : ℝ) * Real.exp (-8)^h := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ)^h * Real.exp (-8)^h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by
        have h : Real.exp (-8) ≤ Real.exp (-7) := Real.exp_le_exp.mpr (by norm_num)
        linarith [exp_neg_seven]) h

/-- One event for all slots, centered at the true bias. -/
theorem simultaneous_tail {n T k : ℕ} [NeZero n] (hn : n ≤ 2^k) (hu : 2^k ≤ 2*n)
    (hk : 4 ≤ k) (ht : T < 2^k) (z : Bits n) {A : ℝ} (hA : 0 ≤ A) :
    let L := dyadic p T k
    chance (fun σ : Equiv.Perm (Fin n) ↦ ∃ j,
      16 * Real.sqrt (A + (L.plan.label k j : ℝ)) * L.plan.sigma k j <
        |(L.value (padding hn σ) j z : ℝ) - center z (L.observation hn j)|) ≤
      32 * Real.exp (-8 * A) := by
  intro L
  refine le_trans (chance_exists (fun j σ ↦
    16 * Real.sqrt (A + (L.plan.label k j : ℝ)) * L.plan.sigma k j <
      |(L.value (padding hn σ) j z : ℝ) - center z (L.observation hn j)|)) ?_
  calc
    _ ≤ ∑ j, (16 * Real.exp (-8 * A)) * Real.exp (-8) ^ L.plan.label k j := by
      apply sum_le_sum
      intro j _
      refine (permutation_tail (p := p) hn hu hk ht z j
        (r := 16 * Real.sqrt (A + (L.plan.label k j : ℝ))) (by positivity)).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      dsimp [L]
      ring_nf
    _ ≤ 16 * Real.exp (-8 * A) * 2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (label_sum T k) (by positivity)
    _ = _ := by ring

end Layout
end SparseCounting
