import SparseCounting.WalshLower

/-!
# Rounding logarithmic rank budgets
-/

noncomputable section
open Matrix
namespace SparseCounting
variable {K : Type} [Field K] {F : (n : ℕ) → Matrix (Bits n) (Bits n) K}

def LogRankLower (F : (n : ℕ) → Matrix (Bits n) (Bits n) K) : Prop :=
  ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) (a : ℝ) (R : ℕ), N ≤ n →
    Real.logb 2 3 ≤ a → a ≤ n → PRankLE (F n) ((2 : ℝ)^(-a)) R →
    Real.sqrt (n*a) ≤ C * Real.logb 2 R

theorem rank_round (R : ℕ) :
    ∃ d : ℕ, R ≤ 2^d ∧ (d : ℝ) ≤ Real.logb 2 R + 1 := by
  by_cases hr : 1 < R
  · refine ⟨Nat.clog 2 R, Nat.le_pow_clog (by decide) _, ?_⟩
    have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hr
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show (0 : ℝ) < 2^(Nat.clog 2 R).pred by positivity)
      (show (2 : ℝ)^(Nat.clog 2 R).pred ≤ R by exact_mod_cast h.le)
    rw [log_two_pow] at hl
    have hu : Nat.clog 2 R ≤ (Nat.clog 2 R).pred + 1 := by rw [Nat.pred_eq_sub_one]; omega
    exact (show (Nat.clog 2 R : ℝ) ≤ ((Nat.clog 2 R).pred : ℝ) + 1 by exact_mod_cast hu).trans
      (by linarith)
  · refine ⟨0, by simp; omega, ?_⟩
    rcases (show R = 0 ∨ R = 1 by omega) with rfl | rfl <;> simp

theorem BitLower.to_log (h : BitLower F) : LogRankLower F := by
  obtain ⟨N,C,hC,h⟩ := h
  refine ⟨max N ⌈(4*C)^2⌉₊, 2*C, by positivity, ?_⟩
  intro n a R hn ha hu hp
  obtain ⟨d,hd,hlog⟩ := rank_round R
  obtain ⟨hn,hc⟩ := max_le_iff.mp hn
  have hl := (h n a d hn ha hu (hp.mono le_rfl hd)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hlog 1) hC.le)
  have hs : 4*C ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
  linarith [hs.trans (height_bounds ha hu).1]

theorem walsh_lower (hw : WalshRigidity K) (h2 : (2 : K) ≠ 0) : LogRankLower (walsh K) :=
  (walsh_bit_lower hw h2).to_log

theorem walsh_uniform_lower (hw : WalshRigidity K) (h2 : (2 : K) ≠ 0) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) (a : ℝ) (R : ℕ), N ≤ n →
      Real.logb 2 3 ≤ a → a ≤ n → UniformRankLE (walsh K n) ((2 : ℝ)^(-a)) R →
      Real.sqrt (n*a) ≤ C * Real.logb 2 R := by
  obtain ⟨N,C,hC,h⟩ := walsh_lower hw h2
  exact ⟨N,C,hC, fun n a R hn ha hu hp ↦ h n a R hn ha hu ((walsh_uniform_iff _ _ _).mp hp)⟩

end SparseCounting
