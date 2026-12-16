import SparseCounting.Pattern

/-!
# Conditioning on total Hamming weight

A uniformly permuted fixed input has, on any half of its positions,
event probabilities at most twice the corresponding product probabilities.
-/
noncomputable section
open Finset MeasureTheory
namespace SparseCounting

variable {α β : Type*} [Fintype α] [Fintype β]

theorem law_comp [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → β) (P : β → Prop) :
    μ.real {a | P (f a)} = ∑ b, μ.real {a | f a = b} * flag (P b) := by
  classical
  simp only [event_atoms, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single (f a)]
  · simp [flag]
  · intro b _ hb
    rw [flag_false (Ne.symm hb), mul_zero, zero_mul]
  · simp

variable {n : ℕ} [NeZero n]

theorem cylinder (z y : Bits n) (S : Finset (Fin n)) :
    (productLaw z n).real {x | agrees S y x} = ∏ i ∈ S, freq z (y i) := by
  let s (i : Fin n) : Set Bool := if i ∈ S then {y i} else Set.univ
  have he : {x | agrees S y x} = Set.univ.pi s := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_univ_pi, agrees]
    constructor
    · intro h i
      by_cases hi : i ∈ S <;> simp [s, hi, h]
    · intro h i hi
      simpa [s, hi] using h i
  rw [he, Measure.real_def, productLaw, Measure.pi_pi, ENNReal.toReal_prod]
  calc
    _ = ∏ i, if i ∈ S then freq z (y i) else (1 : ℝ) := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · simpa only [s, hi, ↓reduceIte, Measure.real_def] using bitLaw_atom z (y i)
      · simp only [s, hi, ↓reduceIte, measure_univ, ENNReal.toReal_one]
    _ = _ := by rw [prod_ite_mem univ S (fun i ↦ freq z (y i)), univ_inter]

/-- A predicate may use all the bits in S jointly. -/
def DependsOn (S : Finset (Fin n)) (P : Bits n → Prop) : Prop :=
  ∀ x y, agrees S x y → (P x ↔ P y)

theorem permutation_domination (z : Bits n) (S : Finset (Fin n)) (hS : 2 * S.card ≤ n)
    (P : Bits n → Prop) (hp : DependsOn S P) :
    chance (fun σ : Equiv.Perm (Fin n) ↦ P (z ∘ σ)) ≤
      2 * (productLaw z n).real {x | P x} := by
  let view (x : Bits n) (i : S) := x i
  let fill (y : S → Bool) (i : Fin n) := if h : i ∈ S then y ⟨i, h⟩ else false
  have he (x : Bits n) (y : S → Bool) : view x = y ↔ agrees S (fill y) x := by
    constructor
    · rintro rfl i hi
      simp [fill, view, hi]
    · intro h
      funext i
      simpa [view, fill, i.property] using h i i.property
  have hf (x : Bits n) : P x = P (fill (view x)) :=
    propext (hp _ _ ((he x (view x)).mp rfl)).symm
  let Q (y : S → Bool) := P (fill y)
  have eq : P = fun x ↦ Q (view x) := funext hf
  rw [eq, chance_comp (fun σ : Equiv.Perm (Fin n) ↦ view (z ∘ σ)) Q,
    law_comp (productLaw z n) view Q, Finset.mul_sum]
  apply sum_le_sum
  intro y _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (flag_nonneg _)
  simp only [he, cylinder]
  exact permMass_half z (fill y) S hS

end SparseCounting
