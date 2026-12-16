import SpectralCounting.Plane
import OAI.LinearAlgebra.SpectralBooks.EveryField

/-!
# Fourier rigidity, probabilistic rank and public-coin communication

The entire existence input enters through `spectralPlane`. The proofs
below use the counting project's rectangle saturation and rigidity
arguments, including its finite two-phase estimate.
-/

noncomputable section
open Matrix SparseCounting SparseCounting.Fourier

namespace SpectralCounting

/-- Prices from the finite-dimensional spectral plane over every field. -/
theorem spectralPlane : SpectralPlane :=
  of_convex_planes OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane

/-- Both estimates of Williams's Theorem 1 for any full character table. -/
theorem williams {G H K : Type} [Fintype G] [Fintype H] [AddCommGroup G] [Field K]
    {F : Matrix G H K} (hf : IsCharacterTable F) (hm : 16 ≤ Real.logb 2 (Fintype.card G)) :
    let N := (Fintype.card G : ℝ)
    let m := Real.logb 2 N
    (∀ (a : ℝ) (B E : Matrix G H K), 16 ≤ a → a ≤ m → F = B + E →
      (supportSize E : ℝ) ≤ 2^(-a) * N^2 → Real.sqrt (m*a)/7 < Real.logb 2 B.rank) ∧
    (2 : ℝ)^(-(16 : ℝ)) * N^2 < (rigidity F ⌊(2 : ℝ)^(Real.sqrt m / 2)⌋₊ : ℝ) :=
  williams_theorem_one spectralPlane hf hm

/-- The evaluation matrix over a field with the requisite primitive root. -/
theorem from_primitive_root (G K : Type) [AddCommGroup G] [Fintype G] [Field K]
    (hn : (Fintype.card G : K) ≠ 0) {ζ : K}
    (hz : IsPrimitiveRoot ζ (AddMonoid.exponent G))
    (hm : 16 ≤ Real.logb 2 (Fintype.card G)) :
    let _ := characterFintype G K
    let F := characterTable G K
    let N := (Fintype.card G : ℝ)
    let m := Real.logb 2 N
    (∀ (a : ℝ) (B E : Matrix G (AddChar G K) K), 16 ≤ a → a ≤ m → F = B + E →
      (supportSize E : ℝ) ≤ 2^(-a) * N^2 → Real.sqrt (m*a)/7 < Real.logb 2 B.rank) ∧
    (2 : ℝ)^(-(16 : ℝ)) * N^2 < (rigidity F ⌊(2 : ℝ)^(Real.sqrt m / 2)⌋₊ : ℝ) :=
  williams_from_primitive_root spectralPlane G K hn hz hm

theorem walsh_rigidity {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 16 ≤ n) :
    let N := (2 : ℝ)^n
    (∀ (a : ℝ) (B E : Matrix (Bits n) (Bits n) K),
      16 ≤ a → a ≤ n → walsh K n = B + E → (supportSize E : ℝ) ≤ 2^(-a) * N^2 →
      Real.sqrt (n*a)/7 < Real.logb 2 B.rank) ∧
    (2 : ℝ)^(-(16 : ℝ)) * N^2 < (rigidity (walsh K n) ⌊(2 : ℝ)^(Real.sqrt n / 2)⌋₊ : ℝ) :=
  williams_walsh spectralPlane h2 hn

/-- Sharp pointwise probabilistic rank in every fixed prime characteristic. -/
theorem majority_rank (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    SharpRank (majAnd K) :=
  majority_rank_from_geometry spectralPlane p K

theorem walsh_rank (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (h2 : (2 : K) ≠ 0) : SharpRank (walsh K) :=
  RectangleGeometry.walsh_rank spectralPlane.rectangles p h2

theorem character_rank (p : ℕ) [Fact p.Prime] {K G H : Type} [Field K] [CharP K p]
    [Fintype G] [Fintype H] [AddCommGroup G] {T : Matrix G H K}
    (ht : IsCharacterTable T) (hc : 2 ≤ Fintype.card G) :
    ∃ (N : ℕ) (C D : ℝ), 0 < C ∧ 0 < D ∧ ∀ (n : ℕ) (a : ℝ), N ≤ n →
      Real.logb 2 3 ≤ a → a ≤ n →
      (∃ d : ℕ, (d : ℝ) ≤ C * Real.sqrt (n*a) ∧
        MeasureRankLE (tensorTable T n) ((2 : ℝ)^(-a)) (2^d)) ∧
      (∀ R : ℕ, MeasureRankLE (tensorTable T n) ((2 : ℝ)^(-a)) R →
        Real.sqrt (n*a) ≤ D * Real.logb 2 R) :=
  RectangleGeometry.characters spectralPlane.rectangles p ht hc

/-- Both public-coin lower bounds for majority of coordinatewise ANDs. -/
theorem communication :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (n c : ℕ), N ≤ n →
      (AMCostLE (majAnd (ZMod 3) n) c ∨ CoAMCostLE (majAnd (ZMod 3) n) c) →
      Real.sqrt n ≤ C*c :=
  communication_from_geometry spectralPlane

end SpectralCounting
