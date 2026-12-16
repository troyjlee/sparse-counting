import SparseCounting.RankSum

/-!
# Lagrange interpolation on a finite alphabet
-/

noncomputable section
open Matrix Finset
namespace SparseCounting
variable {α β K : Type} [Fintype α] [Fintype β] [Field K] {ε : ℝ} {d : ℕ}

def lagrangeMatrix (M : Matrix α β K) (t : K) (S : Finset K) :=
  Matrix.of fun x y ↦ ∏ u ∈ S, (M x y - u) / (t - u)

theorem rank_lagrange (M : Matrix α β K) (t : K) (S : Finset K) :
    (lagrangeMatrix M t S).rank ≤ (M.rank+1)^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [lagrangeMatrix,prod_empty,card_empty,pow_zero]
    exact rank_constant _
  | @insert u S hu ih =>
    let A := (t-u)⁻¹ • (M - Matrix.of (fun _ _ ↦ u))
    have hA : A.rank ≤ M.rank+1 := (rank_scale _ _).trans
      ((rank_minus _ _).trans (Nat.add_le_add le_rfl (rank_constant _)))
    have he : lagrangeMatrix M t (insert u S) = entryMul A (lagrangeMatrix M t S) := by
      ext x y
      simp only [lagrangeMatrix, of_apply, prod_insert hu, entryMul, A,
        Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [he,card_insert_of_notMem hu,pow_succ']
    exact (rank_entryMul _ _).trans (Nat.mul_le_mul hA ih)

open scoped Classical in
def symbolMatrix (F : Matrix α β K) (t : K) :=
  Matrix.of fun x y ↦ if F x y = t then (1 : K) else 0

omit [Fintype α] [Fintype β] in
theorem binary_symbol (F : Matrix α β K) (t : K) : BinaryMatrix (symbolMatrix F t) := by
  intro x y
  rw [symbolMatrix,of_apply]
  split <;> simp

omit [Fintype α] [Fintype β] in
theorem sum_symbol {F : Matrix α β K} {S : Finset K} (hf : ∀ x y, F x y ∈ S) :
    (∑ t ∈ S, t • symbolMatrix F t) = F := by
  classical
  ext x y
  rw [Matrix.sum_apply,sum_eq_single (F x y)]
  · simp [symbolMatrix]
  · intro t _ ht
    simp [symbolMatrix,Ne.symm ht]
  · exact fun h ↦ (h (hf x y)).elim

theorem PRankLE.symbol {F : Matrix α β K} {S : Finset K} (h : PRankLE F ε (2^d))
    (hf : ∀ x y, F x y ∈ S) (t : K) :
    PRankLE (symbolMatrix F t) ε (2^((d+1)*S.card)) := by
  classical
  obtain ⟨Ω,fi,ne,M,hr,he⟩ := h
  refine ⟨Ω,fi,ne,fun i ↦ lagrangeMatrix (M i) t (S.erase t),?_,?_⟩
  · intro i
    rw [pow_mul]
    refine (rank_lagrange _ _ _).trans ?_
    exact (Nat.pow_le_pow_left ((Nat.add_le_add (hr i) le_rfl).trans (extra_bit d)) _).trans
      (Nat.pow_le_pow_right (by positivity) (card_le_card (erase_subset _ _)))
  intro x y
  refine le_trans (chance_mono ?_) (he x y)
  intro i hi hxy
  apply hi
  change (∏ u ∈ S.erase t, (M i x y - u) / (t-u)) = _
  rw [symbolMatrix,of_apply,hxy]
  split
  · next ht =>
    rw [ht]
    exact prod_eq_one fun u hu ↦ div_self (sub_ne_zero.mpr (Ne.symm (mem_erase.mp hu).1))
  · next ht =>
    exact prod_eq_zero (mem_erase.mpr ⟨ht,hf x y⟩) (by simp)

end SparseCounting
