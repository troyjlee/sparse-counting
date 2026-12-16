import SparseCounting.Vote
import SparseCounting.LowerLog

/-!
# Reducing pointwise error by a constant factor

The number of iterations depends only on the requested factor. All
rank budgets are measured in bits.
-/

noncomputable section
open Matrix
namespace SparseCounting

variable {α β K : Type} [Fintype α] [Fintype β] [Field K]
  {F : Matrix α β K} {ε : ℝ} {d : ℕ}

theorem PRankLE.iterate (h : PRankLE F ε (2^d)) (hf : BinaryMatrix F)
    (he : ε ≤ 4/9) (k : ℕ) :
    PRankLE F ((19/20)^k * ε) (2^(5^k * (d+1))) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    exact h.mono le_rfl (Nat.pow_le_pow_right (by decide) (by omega))
  | succ k ih =>
    have hu : (19/20)^k * ε ≤ 4/9 :=
      (mul_le_mul_of_nonneg_left he (by positivity)).trans
        (mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
    rw [pow_succ', mul_assoc]
    refine (ih.three hf hu (by exact Nat.one_le_pow _ _ (by decide))).mono le_rfl ?_
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, ← pow_add]
    refine Nat.pow_le_pow_right (by decide) ?_
    rw [pow_succ']
    have : 0 < 5^k * (d+1) := by positivity
    nlinarith

theorem amplification {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, ∀ {α β K : Type} [Fintype α] [Fintype β] [Field K]
      {F : Matrix α β K} {ε : ℝ} {d : ℕ}, BinaryMatrix F → 0 ≤ ε → ε ≤ 4/9 →
      PRankLE F ε (2^d) → PRankLE F (η * ε) (2^(L*(d+1))) := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hη (show (19/20 : ℝ) < 1 by norm_num)
  refine ⟨5^k,?_⟩
  intro α β K _ _ _ F ε d hf h0 he h
  exact (h.iterate hf he k).mono (mul_le_mul_of_nonneg_right hk.le h0) le_rfl

theorem extra_bit (d : ℕ) : 2^d + 1 ≤ 2^(d+1) := by
  rw [pow_succ]
  have : 0 < 2^d := by positivity
  omega

end SparseCounting
