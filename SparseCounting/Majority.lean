import SparseCounting.CubeDegree
import SparseCounting.FiniteLaw
import Mathlib.Data.Nat.Choose.Sum

/-!
# The majority obstruction over any field
-/

open Finset
namespace SparseCounting
variable {n d s h : ℕ} {K : Type*} [Field K]

def threshold (n : ℕ) := (n+1)/2

def majority (K : Type*) [Field K] (z : Bits n) : K :=
  if threshold n ≤ (ones z).card then 1 else 0

theorem cubeEval_sparse (c : Bottom n d → K) :
    Sparse (cubeEval c) d (Fintype.card (Bottom n d)) :=
  ⟨Bottom n d, inferInstance, c, Subtype.val, le_rfl, fun i ↦ i.property, fun _ ↦ rfl⟩

theorem bottom_card (n d : ℕ) :
    Fintype.card (Bottom n d) = ∑ i ∈ range (d+1), n.choose i := by
  rw [Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (d+1)) (by
    intro u hu
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hu).2))]
  apply sum_congr rfl
  intro i hi
  have he : ((univ.filter fun u : Finset (Fin n) ↦ u.card ≤ d).filter fun u ↦ u.card = i) =
      powersetCard i univ := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    have := mem_range.mp hi
    omega
  rw [he, card_powersetCard, card_univ, Fintype.card_fin]

theorem failures_card {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    failures P = Fintype.card {i // P i} := by
  rw [Fintype.card_subtype, failures]
  congr

theorem bottom_count (n d : ℕ) :
    failures (fun z : Bits n ↦ (ones z).card ≤ d) = Fintype.card (Bottom n d) := by
  rw [failures_card]
  apply Fintype.card_congr
  exact ⟨fun z ↦ ⟨ones z.val,z.property⟩, fun u ↦ ⟨vertex u.val, by
    rw [ones_vertex]; exact u.property⟩, fun z ↦ Subtype.ext (vertex_ones _),
    fun u ↦ Subtype.ext (ones_vertex _)⟩

/-- The number of disagreements is at least the size of the Hamming
ball of radius t-h. -/
theorem majority_errors {f : Bits n → K} (hf : Sparse f d s) (hd : d < h)
    (hh : h ≤ threshold n) :
    (∑ i ∈ range (threshold n - h + 1), n.choose i) ≤
      failures (fun z ↦ f z ≠ majority K z) := by
  classical
  let k := threshold n - h
  let E := {z : Bits n // f z ≠ majority K z}
  let L : (Bottom n k → K) →ₗ[K] (E → K) :=
    { toFun := fun c z ↦ cubeEval c z.val
      map_add' := by intros; funext z; simp [cubeEval, add_mul, sum_add_distrib]
      map_smul' := by intros; funext z; simp [cubeEval, mul_sum, mul_assoc] }
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    have hz (z : Bits n) (he : f z ≠ majority K z) : cubeEval c z = 0 :=
      congrFun hc (⟨z, he⟩ : E)
    have hq := cubeEval_sparse c
    have hprod : ∀ z, f z * cubeEval c z = 0 := by
      apply (hf.mul hq).bottom_zero
      intro z hu
      by_cases he : f z = majority K z
      · have ht : ¬threshold n ≤ (ones z).card := by unfold k at hu; omega
        rw [he, majority, ite_eq_right ht, zero_mul]
      · rw [hz z he, mul_zero]
    have hall : ∀ z, cubeEval c z = 0 := by
      apply hq.top_zero
      intro z hu
      by_cases he : f z = majority K z
      · have ht : threshold n ≤ (ones z).card := by
          unfold k threshold at *
          omega
        have h0 := hprod z
        rwa [he, majority, ite_eq_left ht, one_mul] at h0
      · exact hz z he
    exact cubeEval_zero _ fun z _ ↦ hall z
  have hc := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Module.finrank_pi] at hc
  rw [← bottom_card, failures_card]
  exact hc

end SparseCounting
