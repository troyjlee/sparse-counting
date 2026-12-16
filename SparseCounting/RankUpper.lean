import SparseCounting.ProbRank
import SparseCounting.ExtendTable
import SparseCounting.Majority

/-!
# Probabilistic rank from sparse counting

One draw of the count table supplies low-rank matrices for every
function of intersection size on the same good event.
-/

noncomputable section
open Matrix
namespace SparseCounting

variable {n : ℕ}

def intersection (x y : Bits n) : Bits n := fun i ↦ x i && y i

def overlap (x y : Bits n) : ℕ := (ones (intersection x y)).card

def majAnd (K : Type) [Field K] (n : ℕ) : Matrix (Bits n) (Bits n) K :=
  Matrix.of fun x y ↦ majority K (intersection x y)

def walsh (K : Type) [Field K] (n : ℕ) : Matrix (Bits n) (Bits n) K :=
  Matrix.of fun x y ↦ (-1 : K) ^ overlap x y

theorem intersection_upper (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a : ℝ), 1 ≤ a →
      ∃ d : ℕ, (d : ℝ) ≤ C * Real.sqrt (n*a) ∧
        ∀ f : Fin (n+1) → K,
          PRankLE (Matrix.of fun x y : Bits n ↦ f (weight (intersection x y)))
            ((2 : ℝ)^(-a)) (2^d) := by
  obtain ⟨C,hC,h⟩ := counting_field p K
  refine ⟨C,hC,?_⟩
  intro n a ha
  obtain ⟨d,Ω,fi,ne,P,hd,hs,_,he⟩ := h n a ha
  refine ⟨d, hd, fun f ↦ ⟨Ω,fi,ne, fun i ↦ (P i).onAnd f id id, ?_, ?_⟩⟩
  · exact fun i ↦ ((P i).rank_onAnd_le f id id).trans (hs i)
  · intro x y
    refine le_trans (chance_mono ?_) (he (intersection x y))
    exact fun i hi hc ↦ hi ((P i).read_correct f hc)

theorem rank_upper (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a : ℝ), 1 ≤ a →
      ∃ d : ℕ, (d : ℝ) ≤ C * Real.sqrt (n*a) ∧
        PRankLE (majAnd K n) ((2 : ℝ)^(-a)) (2^d) ∧
        PRankLE (walsh K n) ((2 : ℝ)^(-a)) (2^d) := by
  obtain ⟨C,hC,h⟩ := intersection_upper p K
  refine ⟨C,hC,?_⟩
  intro n a ha
  obtain ⟨d,hd,hf⟩ := h n a ha
  exact ⟨d,hd,hf (fun j ↦ if threshold n ≤ j.val then 1 else 0),hf (fun j ↦ (-1)^j.val)⟩

end SparseCounting
