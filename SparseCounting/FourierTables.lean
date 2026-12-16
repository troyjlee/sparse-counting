import SparseCounting.FourierBounds
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-!
# Williams's field hypotheses and the Walsh specialization

A primitive root of order equal to the exponent of the group gives
exactly the right number of field-valued characters. Use their evaluation
matrix directly. The Walsh specialization uses the usual bit indices.
-/

noncomputable section
open Matrix
namespace SparseCounting
namespace Fourier

variable (G K : Type) [AddCommGroup G] [Fintype G] [Field K]

def characterTable : Matrix G (AddChar G K) K :=
  Matrix.of fun x χ ↦ χ x

def characterUnits : AddChar G K ≃ (Multiplicative G →* Kˣ) :=
  AddChar.toMonoidHomEquiv.trans MonoidHom.toHomUnitsMulEquiv.toEquiv

abbrev characterFintype : Fintype (AddChar G K) :=
  let _ := Fintype.ofFinite (Multiplicative G →* Kˣ)
  Fintype.ofEquiv _ (characterUnits G K).symm

theorem character_table_of_primitive_root [Fintype (AddChar G K)]
    (hn : (Fintype.card G : K) ≠ 0) {ζ : K} (hz : IsPrimitiveRoot ζ (AddMonoid.exponent G)) :
    IsCharacterTable (characterTable G K) := by
  let _ : HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative G)) :=
    ⟨⟨ζ,hz⟩,inferInstance⟩
  have h := (Nat.card_congr (characterUnits G K)).trans
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative G) K)
  refine ⟨?_,hn,Equiv.refl _,fun _ _ ↦ rfl⟩
  simpa only [Nat.card_eq_fintype_card,Fintype.card_multiplicative] using h

end Fourier

open SparseCounting.Fourier

/-- Williams's Theorem 1 for the canonical evaluation matrix. -/
theorem williams_from_primitive_root (plane : SpectralPlane) (G K : Type)
    [AddCommGroup G] [Fintype G] [Field K] (hn : (Fintype.card G : K) ≠ 0)
    {ζ : K} (hz : IsPrimitiveRoot ζ (AddMonoid.exponent G))
    (hm : 16 ≤ Real.logb 2 (Fintype.card G)) :
    let _ := characterFintype G K
    let F := characterTable G K
    let N := (Fintype.card G : ℝ)
    let m := Real.logb 2 N
    (∀ (a : ℝ) (B E : Matrix G (AddChar G K) K), 16 ≤ a → a ≤ m → F = B+E →
      (supportSize E : ℝ) ≤ 2^(-a)*N^2 → Real.sqrt (m*a)/7 < Real.logb 2 B.rank) ∧
    (2 : ℝ)^(-(16 : ℝ))*N^2 < (rigidity F ⌊(2 : ℝ)^(Real.sqrt m / 2)⌋₊ : ℝ) := by
  let _ := characterFintype G K
  exact williams_theorem_one plane (character_table_of_primitive_root G K hn hz) hm

/-- Both rigidity bounds on the usual Walsh matrix in characteristic other than two. -/
theorem williams_walsh (plane : SpectralPlane) {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {n : ℕ} (hn : 16 ≤ n) :
    let N := (2 : ℝ)^n
    (∀ (a : ℝ) (B E : Matrix (Fin n → Bool) (Fin n → Bool) K),
      16 ≤ a → a ≤ n → walsh K n = B+E → (supportSize E : ℝ) ≤ 2^(-a)*N^2 →
      Real.sqrt (n*a)/7 < Real.logb 2 B.rank) ∧
    (2 : ℝ)^(-(16 : ℝ))*N^2 < (rigidity (walsh K n) ⌊(2 : ℝ)^(Real.sqrt n / 2)⌋₊ : ℝ) := by
  let _ : AddCommGroup Bool := finTwoEquiv.symm.addCommGroup
  have ht : IsCharacterTable (binaryTable K) := binary_character h2
  have hw := ht.tensor n
  rw [binary_power] at hw
  have hc : (Fintype.card (Fin n → Bool) : ℝ) = 2^n := by simp
  have hm : Real.logb 2 ((2 : ℝ)^n) = n := by
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
  have h := williams_theorem_one plane hw (by rw [hc,hm]; exact_mod_cast hn)
  simpa only [hc,hm] using h

end SparseCounting
