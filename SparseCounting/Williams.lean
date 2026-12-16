import SparseCounting.PriceRigidity
import SparseCounting.CharacterTable
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Williams's rigidity theorem for finite Fourier matrices

The hypothesis below states the rectangle consequences of the geometric
theorems in Section 2 of The logarithmic exponent of finite Fourier
transforms. Only algebraically closed fields occur in that hypothesis.
The conclusion of Williams's Theorem 1 holds over the original field.
-/

noncomputable section
open Matrix
namespace SparseCounting
namespace Fourier

/-- The external geometric input, restricted to the matrix formats used
in the proof. The assignment may depend on the target table. -/
def RectangleGeometry : Prop :=
  ∀ {α β K : Type} [Fintype α] [Fintype β] [AddCommGroup α] [Field K] [IsAlgClosed K]
    {F : Matrix α β K}, IsCharacterTable F →
    ∃ P : RectanglePrice α β K (Real.logb 2 (Fintype.card α)), Saturates P F

variable {α β K : Type} [Fintype α] [Fintype β] [Field K]

theorem support_map {L : Type} [Field L] (φ : K →+* L) (M : Matrix α β K) :
    supportSize (M.map φ) = supportSize M := by
  unfold supportSize
  congr 1
  funext p
  exact propext (map_ne_zero_iff φ φ.injective)

theorem strict_log_mono {b : ℝ} (hb : 0 ≤ b) {r R : ℕ}
    (h : b < Real.logb 2 r) (hr : r ≤ R) : b < Real.logb 2 R := by
  have hp : (0 : ℝ) < r := by
    by_contra! hz
    have he : (r : ℝ) = 0 := le_antisymm hz (Nat.cast_nonneg _)
    rw [he,Real.logb,Real.log_zero,zero_div] at h
    exact h.not_ge hb
  exact h.trans_le (Real.logb_le_logb_of_le (by norm_num) hp (Nat.cast_le.mpr hr))

variable [AddCommGroup α] {F B E : Matrix α β K} {a : ℝ}

/-- Williams, Theorem 1, with the strict constant and the full precision
range. Here m = log₂ |α|, so the assumptions include m ≥ 16. -/
theorem williams (geometry : RectangleGeometry) (hf : IsCharacterTable F)
    (ha : 16 ≤ a) (ham : a ≤ Real.logb 2 (Fintype.card α)) (hd : F = B+E)
    (hs : (supportSize E : ℝ) ≤ 2^(-a) * (Fintype.card α : ℝ)^2) :
    Real.sqrt (Real.logb 2 (Fintype.card α) * a) / 7 < Real.logb 2 B.rank := by
  let φ := algebraMap K (AlgebraicClosure K)
  obtain ⟨P,hP⟩ := geometry (hf.map φ)
  have he : F.map φ = B.map φ + E.map φ := by ext; simp [hd]
  have hu := price_rigidity Fintype.card_pos hP ha ham he (by rwa [support_map])
  exact strict_log_mono (by positivity) hu (rank_map_le φ B)

/-- The error fraction formulation used in the rank and communication proofs. -/
theorem williams_uniform (geometry : RectangleGeometry) (hf : IsCharacterTable F)
    (ha : 16 ≤ a) (ham : a ≤ Real.logb 2 (Fintype.card α)) {R : ℕ}
    (h : UniformRankLE F ((2 : ℝ)^(-a)) R) :
    Real.sqrt (Real.logb 2 (Fintype.card α) * a) / 7 < Real.logb 2 R := by
  obtain ⟨B,hr,he⟩ := h
  have hs : (supportSize (F-B) : ℝ) ≤ 2^(-a) * (Fintype.card α : ℝ)^2 := by
    rw [support_sub]
    rw [chance_fraction,Fintype.card_prod,hf.square,Nat.cast_mul,← sq,
      div_le_iff₀ (by positivity)] at he
    exact he
  exact strict_log_mono (by positivity) (williams geometry hf ha ham
    (show F = B + (F-B) by abel) hs) hr

end Fourier
end SparseCounting
