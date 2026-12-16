import SparseCounting.Sparse
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Collected multilinear polynomials

A dictionary is indexed by squarefree monomials. The compiler inserts
terms by addition and deletes zero entries. Uniqueness lets us apply
a semantic sparsity estimate to the output of a specified computation.
-/

noncomputable section
open Finset

namespace SparseCounting.Expansion

abbrev Poly (n : ℕ) (K : Type) [Field K] := Finset (Fin n) →₀ K

variable {m n : ℕ} {K : Type} [Field K]

def eval (z : Bits n) : Poly n K →ₗ[K] K :=
  Finsupp.linearCombination K (fun a ↦ monomial K a z)

theorem eval_sum (z : Bits n) (P : Poly n K) :
    eval z P = ∑ a ∈ P.support, P a * monomial K a z := by
  simp only [eval, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]

@[simp] theorem eval_single (z : Bits n) (s : Finset (Fin n)) (c : K) :
    eval z (Finsupp.single s c) = c * monomial K s z := by
  rw [eval, Finsupp.linearCombination_single, smul_eq_mul]

/-- A nonzero dictionary has a nonzero value at an inclusion-minimal key. -/
theorem faithful (P : Poly n K) (h : ∀ z, eval z P = 0) : P = 0 := by
  by_contra hn
  obtain ⟨s,hs,hmin⟩ := exists_min_image P.support Finset.card
    (Finsupp.support_nonempty_iff.mpr hn)
  let z : Bits n := fun i ↦ decide (i ∈ s)
  have hv : monomial K s z = 1 := prod_eq_one fun i hi ↦ by simp [z, hi, bit]
  have he := h z
  rw [eval_sum, sum_eq_single_of_mem s hs, hv, mul_one] at he
  · exact Finsupp.mem_support_iff.mp hs he
  · intro t ht hne
    have hsub : ¬ t ⊆ s := fun e ↦
      (hmin t ht).not_gt (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨e,hne⟩))
    obtain ⟨i,hi,hi'⟩ := not_subset.mp hsub
    have hz : bit K (z i) = 0 := by simp [bit, z, hi']
    rw [monomial, prod_eq_zero hi hz, mul_zero]

/-- Collecting repeated monomials preserves both bounds even if there are
cancellations. The sparse witness is used only to prove the bounds. -/
theorem collected {d b : ℕ} (P : Poly n K) (h : Sparse (fun z ↦ eval z P) d b) :
    P.support.card ≤ b ∧ ∀ s ∈ P.support, s.card ≤ d := by
  obtain ⟨I, fi, c, v, hi, hd, hv⟩ := h
  let Q : Poly n K := ∑ i, Finsupp.single (v i) (c i)
  have he : P = Q := by
    apply sub_eq_zero.mp
    apply faithful
    intro z
    simp only [map_sub, Q, map_sum, eval_single, hv, sub_self]
  have hs : Q.support ⊆ univ.image v := by
    intro s hmem
    contrapose! hmem
    simp only [Finsupp.mem_support_iff, ne_eq, not_not, Q, Finsupp.finsetSum_apply]
    apply sum_eq_zero
    intro i h
    simp [show v i ≠ s from fun e ↦ hmem (mem_image.mpr ⟨i,h,e⟩)]
  rw [he]
  refine ⟨(card_le_card hs).trans (card_image_le.trans (by simpa using hi)), ?_⟩
  intro s h
  obtain ⟨i,_,rfl⟩ := mem_image.mp (hs h)
  exact hd i

def times (P Q : Poly n K) : Poly n K :=
  ∑ a ∈ P.support, ∑ b ∈ Q.support, Finsupp.single (a ∪ b) (P a * Q b)

@[simp] theorem eval_times (z : Bits n) (P Q : Poly n K) :
    eval z (times P Q) = eval z P * eval z Q := by
  simp only [times, map_sum, eval_single, Sparse.monomial_union]
  rw [eval_sum, eval_sum, Finset.sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun b _ ↦ mul_mul_mul_comm _ _ _ _

end SparseCounting.Expansion
