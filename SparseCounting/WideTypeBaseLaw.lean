import SparseCounting.WideTypeSize

/-!
# Logarithmic growth of the base dimensions

The common denominator gives exact linear laws for log E and log I.
We control the rounding of S by a factor of two. The remaining factor
H in the side length is the product of the type class cardinalities.
-/

noncomputable section
open Finset Real
namespace SparseCounting.Wide.Window.Tree

variable {s : Shape} (t : Tree s)

def hRate := ∑ j : t.Node, (t.reach j : ℝ) * (t.step j).entropy
def eRate := ∑ j : t.Node, if (t.step j).shared = .Z then 0
  else (t.reach j : ℝ) * log (t.step j).c
def iRate := 2 * ∑ j : t.Node, if (t.step j).shared = .Z then
  (t.reach j : ℝ) * log (t.step j).c else 0
def sRate := max (max (log 2) (8 * t.iRate)) t.eRate
def baseRate := t.hRate + t.sRate
def minRate (u : ℕ) := min (t.sideRate u) (t.widthRate u)

theorem hIn_nonneg : 0 ≤ t.hIn := by
  refine sum_nonneg fun j _ ↦ ?_
  split
  · exact le_rfl
  · refine mul_nonneg (Rat.cast_nonneg.mpr (t.reach_pos j).le) ?_
    rw [Step.entropy, neg_nonneg]
    refine sum_nonpos fun i _ ↦ ?_
    have hp : (0 : ℝ) < (t.step j).prob i := Rat.cast_pos.mpr ((t.step j).prob_pos i)
    exact mul_nonpos_of_nonneg_of_nonpos hp.le
      (log_nonpos hp.le (by exact_mod_cast (t.step j).prob_le_one i))

variable {t} {M u : ℕ}

theorem log_E_exact (hd : t.denom ∣ M) : log (t.E M) = M * t.eRate := by
  rw [log_E, eRate, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [m_cast hd]
  split <;> ring

theorem log_I_exact (hd : t.denom ∣ M) : log (t.I M) = M * t.iRate := by
  rw [I, Nat.cast_pow, log_pow, log_Ez, iRate, mul_left_comm (M : ℝ)]
  norm_num only [Nat.cast_ofNat]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [m_cast hd]
  split <;> ring

theorem log_S_error (hd : t.denom ∣ M) : |log (t.S M) - M * t.sRate| ≤ log 2 := by
  have h₂ : 0 < (2 : ℕ)^M := pow_pos (by decide) M
  have hI := pow_pos (t.I_pos M) 8
  have h := Round.log_up_error (h₂.trans_le (le_max_left _ _)) (t.E_pos M)
    (x := max (2^M) (t.I M ^ 8))
  rw [Round.log_max h₂ hI, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow, log_I_exact hd,
    log_E_exact hd] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [S, sRate, mul_max_of_nonneg _ _ (Nat.cast_nonneg M), mul_max_of_nonneg _ _
    (Nat.cast_nonneg M), mul_left_comm (M : ℝ) 8]
  exact h

theorem law_I (hd : t.denom ∣ M) : Padding.Law t.I t.iRate 0 M := by
  simp [Padding.Law, log_I_exact hd, mul_comm (M : ℝ)]

namespace Valid

variable (g : t.Valid M u)
include g

theorem log_two : log 2 ≤ log ((M : ℝ) + 1) :=
  (log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3)).trans g.log_three

theorem law_H : Padding.Law t.H t.hRate (t.error u) M := by
  rw [Padding.Law, g.log_H, hRate, mul_comm _ (M : ℝ), mul_sum, ← sum_sub_distrib]
  have h (j : t.Node) :
      |log (t.h M j) - M * ((t.reach j : ℝ) * (t.step j).entropy)| ≤ t.allowance M u := by
    rw [← mul_assoc, ← m_cast g.hd, abs_sub_comm, abs_of_nonneg (g.type_error j).1]
    exact (g.type_error j).2.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show t.arity ≤ t.overhead u by unfold overhead; omega))
      (log_nonneg (by simp)))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ ↦ h j).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, allowance, error, Nat.cast_mul, mul_assoc]

theorem law_S : Padding.Law t.S t.sRate 1 M := by
  rw [Padding.Law, one_mul, mul_comm _ (M : ℝ)]
  exact (log_S_error g.hd).trans g.log_two

theorem law_HS : Padding.Law (fun i ↦ t.H i * t.S i) t.baseRate ((t.error u : ℝ)+1) M := by
  simpa only [baseRate, pow_one, Nat.cast_one, one_mul] using
    g.law_H.mul_pow g.law_S g.H_pos (t.S_pos M) 1

end Valid
end SparseCounting.Wide.Window.Tree
