import SparseCounting.Williams

/-!
# Rigidity as the minimum number of edits

The minimization is over matrices of rank at most R, even when the
field is infinite. The attainable edit counts form a nonempty set of
natural numbers.
-/

noncomputable section
open Matrix
namespace SparseCounting
namespace Fourier
variable {α β K : Type} [Fintype α] [Fintype β] [Field K]

def rigidity (F : Matrix α β K) (R : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ B : Matrix α β K, B.rank ≤ R ∧ supportSize (F-B) = s}

theorem rigidity_attained (F : Matrix α β K) (R : ℕ) :
    ∃ B : Matrix α β K, B.rank ≤ R ∧ supportSize (F-B) = rigidity F R := by
  let S := {s : ℕ | ∃ B : Matrix α β K, B.rank ≤ R ∧ supportSize (F-B) = s}
  have hs : S.Nonempty := ⟨_,0,by simp,rfl⟩
  exact Nat.sInf_mem hs

theorem rigidity_le (F B : Matrix α β K) {R : ℕ} (h : B.rank ≤ R) :
    rigidity F R ≤ supportSize (F-B) :=
  Nat.sInf_le (s := {s : ℕ | ∃ B : Matrix α β K, B.rank ≤ R ∧ supportSize (F-B) = s})
    ⟨B,h,rfl⟩

variable [AddCommGroup α] {F : Matrix α β K} {a : ℝ}

theorem williams_edits (geometry : RectangleGeometry) (hf : IsCharacterTable F)
    (ha : 16 ≤ a) (ham : a ≤ Real.logb 2 (Fintype.card α)) {R : ℕ}
    (hr : (R : ℝ) ≤ 2^(Real.sqrt (Real.logb 2 (Fintype.card α) * a) / 7)) :
    2^(-a) * (Fintype.card α : ℝ)^2 < (rigidity F R : ℝ) := by
  obtain ⟨B,hb,hs⟩ := rigidity_attained F R
  by_contra! he
  rw [← hs] at he
  have ht := strict_log_mono (by positivity) (williams geometry hf ha ham
    (show F = B + (F-B) by abel) he) hb
  by_cases h : R = 0
  · rw [h,Nat.cast_zero,Real.logb_zero] at ht
    exact ht.not_ge (by positivity)
  exact ht.not_ge ((Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr hr)

/-- The constant-error consequence stated after equation (1) in Theorem 1. -/
theorem williams_constant (geometry : RectangleGeometry) (hf : IsCharacterTable F)
    (hm : 16 ≤ Real.logb 2 (Fintype.card α)) :
    (2 : ℝ)^(-(16 : ℝ)) * (Fintype.card α : ℝ)^2 <
      (rigidity F ⌊(2 : ℝ)^(Real.sqrt (Real.logb 2 (Fintype.card α))/2)⌋₊ : ℝ) := by
  refine williams_edits geometry hf le_rfl hm ((Nat.floor_le (by positivity)).trans ?_)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Real.sqrt_mul (by linarith),show Real.sqrt 16 = 4 by
    rw [show (16 : ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  linarith [Real.sqrt_nonneg (Real.logb 2 (Fintype.card α))]

end Fourier
end SparseCounting
