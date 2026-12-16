import SparseCounting.WalshPrice
import SparseCounting.TernaryPrice
import SparseCounting.CharacterValues
import SparseCounting.Communication

/-!
# Rank and communication directly from rectangle geometry

All Fourier rigidity hypotheses in the previous rank reductions are
discharged here by Williams's Theorem 1.
-/

noncomputable section
open Matrix
namespace SparseCounting
namespace Fourier
namespace RectangleGeometry

variable {K : Type} [Field K]

theorem majority (geometry : RectangleGeometry) (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    SharpRank (majAnd K) := by
  by_cases h : p = 2
  · subst p
    exact majAnd_two_bounds (geometry.ternary K)
  have h2 : (2 : K) ≠ 0 := by
    have hn : ¬ p ∣ 2 := fun hd ↦
      ((Nat.dvd_prime Nat.prime_two).mp hd).elim hp.out.ne_one h
    simpa using (mt (CharP.cast_eq_zero_iff K p 2).mp hn)
  exact (rank_bounds p h2 (geometry.walsh h2)).1

theorem walsh_rank (geometry : RectangleGeometry) (p : ℕ) [Fact p.Prime] [CharP K p]
    (h2 : (2 : K) ≠ 0) : SharpRank (SparseCounting.walsh K) :=
  (rank_bounds p h2 (geometry.walsh h2)).2

theorem communication (geometry : RectangleGeometry) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (n c : ℕ), N ≤ n →
      (AMCostLE (majAnd (ZMod 3) n) c ∨ CoAMCostLE (majAnd (ZMod 3) n) c) →
      Real.sqrt n ≤ C*c :=
  communication_lower (geometry.walsh (by decide))

variable {α β : Type} [Fintype α] [Fintype β] [AddCommGroup α] {T : Matrix α β K}

theorem characters (geometry : RectangleGeometry) (p : ℕ) [Fact p.Prime] [CharP K p]
    (ht : IsCharacterTable T) (hc : 2 ≤ Fintype.card α) :
    ∃ (N : ℕ) (C D : ℝ), 0 < C ∧ 0 < D ∧ ∀ (n : ℕ) (a : ℝ), N ≤ n →
      Real.logb 2 3 ≤ a → a ≤ n →
      (∃ d : ℕ, (d : ℝ) ≤ C * Real.sqrt (n*a) ∧
        MeasureRankLE (tensorTable T n) ((2 : ℝ)^(-a)) (2^d)) ∧
      (∀ R : ℕ, MeasureRankLE (tensorTable T n) ((2 : ℝ)^(-a)) R →
        Real.sqrt (n*a) ≤ D * Real.logb 2 R) := by
  obtain ⟨group,hg⟩ := ht.column_group
  obtain ⟨ζ,hz,he⟩ := ht.alphabet
  exact character_bounds p hg Fintype.card_pos hz he (geometry.tensor ht hc)

end RectangleGeometry

theorem IsCharacterTable.uniform_iff {α β K : Type} [Fintype α] [Fintype β]
    [AddCommGroup α] [Field K] {T : Matrix α β K} (ht : IsCharacterTable T)
    {ε : ℝ} (he : 0 ≤ ε) (R : ℕ) : UniformRankLE T ε R ↔ MeasureRankLE T ε R := by
  obtain ⟨group,hg⟩ := ht.column_group
  exact hg.measure_iff he R

end Fourier
end SparseCounting
