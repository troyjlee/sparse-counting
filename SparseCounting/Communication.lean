import SparseCounting.PublicCoins
import SparseCounting.RankMeasure

/-!
# Public-coin AM and coAM for majority of ANDs
-/

noncomputable section
namespace SparseCounting

/-- The same lower bound applies to protocols for either polarity. -/
theorem communication_lower (hw : WalshRigidity (ZMod 3)) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (n c : ℕ), N ≤ n →
      (AMCostLE (majAnd (ZMod 3) n) c ∨ CoAMCostLE (majAnd (ZMod 3) n) c) →
      Real.sqrt n ≤ C*c := by
  obtain ⟨N,C,hC,h⟩ := (majAnd_lower 3 hw).robust (binary_majAnd _)
  refine ⟨max (N+2) ⌈(4*C)^2⌉₊,8*C,by positivity,?_⟩
  intro n c hn hp
  obtain ⟨hn,hc⟩ := max_le_iff.mp hn
  have hu : Real.logb 2 3 ≤ n :=
    log_three_bounds.2.trans (by exact_mod_cast (show 2 ≤ n by omega))
  have he : (4 : ℝ)/3 * 2^(-Real.logb 2 3) = 4/9 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hl := h n _ _ (by omega) le_rfl hu ((public_rank hp).mono he.ge le_rfl)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_two_pow] at hl
  push_cast at hl
  have hs : 4*C ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
  linarith [(height_bounds le_rfl hu).1]

end SparseCounting
