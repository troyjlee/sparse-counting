import SparseCounting.FourierSaturation
import SparseCounting.FourierApplications
import SparseCounting.Rigidity

/-!
# Fourier rigidity and its consequences from the spectral plane

These statements use only the placed tensor hypothesis. For each
consequence with the rectangle theorem as the starting point, see
FourierApplications.lean.
-/

noncomputable section
open Matrix
namespace SparseCounting
open SparseCounting.Fourier

/-- Both claims of Williams's Theorem 1. The matrix can be over any
field with a full character table and invertible group order. -/
theorem williams_theorem_one (plane : SpectralPlane) {α β K : Type}
    [Fintype α] [Fintype β] [AddCommGroup α] [Field K] {F : Matrix α β K}
    (hf : IsCharacterTable F) (hm : 16 ≤ Real.logb 2 (Fintype.card α)) :
    let N := (Fintype.card α : ℝ)
    let m := Real.logb 2 N
    (∀ (a : ℝ) (B E : Matrix α β K), 16 ≤ a → a ≤ m → F = B+E →
      (supportSize E : ℝ) ≤ 2^(-a)*N^2 → Real.sqrt (m*a)/7 < Real.logb 2 B.rank) ∧
    (2 : ℝ)^(-(16 : ℝ))*N^2 < (rigidity F ⌊(2 : ℝ)^(Real.sqrt m / 2)⌋₊ : ℝ) :=
  ⟨fun _ _ _ ha hu hd he ↦ williams plane.rectangles hf ha hu hd he,
    williams_constant plane.rectangles hf hm⟩

theorem majority_rank_from_geometry (plane : SpectralPlane) (p : ℕ)
    [Fact p.Prime] (K : Type) [Field K] [CharP K p] : SharpRank (majAnd K) :=
  RectangleGeometry.majority plane.rectangles p

theorem communication_from_geometry (plane : SpectralPlane) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (n c : ℕ), N ≤ n →
      (AMCostLE (majAnd (ZMod 3) n) c ∨ CoAMCostLE (majAnd (ZMod 3) n) c) →
      Real.sqrt n ≤ C*c :=
  RectangleGeometry.communication plane.rectangles

end SparseCounting
