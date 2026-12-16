import SparseCounting.Rectangles

/-!
# Testing a union of rectangles with two independent forms
-/

noncomputable section
open Matrix Finset
namespace SparseCounting
namespace Rectangles
variable {α β : Type} {k : ℕ} (U : Rectangles α β k)

def squareForm (a : Coeffs k) := entryMul (U.form a) (U.form a)

def test (w : Coeffs k × Coeffs k) :=
  U.squareForm w.1 + U.squareForm w.2 - entryMul (U.squareForm w.1) (U.squareForm w.2)

theorem rank_test [Fintype α] [Fintype β] (w : Coeffs k × Coeffs k) :
    (U.test w).rank ≤ 2*k^2 + k^4 := by
  have h (a) : (U.squareForm a).rank ≤ k*k :=
    (rank_entryMul _ _).trans (Nat.mul_le_mul (U.rank_form a) (U.rank_form a))
  unfold test
  exact (rank_minus _ _).trans ((Nat.add_le_add
    ((rank_plus _ _).trans (Nat.add_le_add (h _) (h _)))
    ((rank_entryMul _ _).trans (Nat.mul_le_mul (h _) (h _)))).trans_eq (by ring))

theorem test_apply (w : Coeffs k × Coeffs k) (x : α) (y : β) :
    U.test w x y = U.form w.1 x y ^ 2 + U.form w.2 x y ^ 2 -
      U.form w.1 x y ^ 2 * U.form w.2 x y ^ 2 := by
  simp only [test, Matrix.sub_apply, Matrix.add_apply, squareForm, entryMul, of_apply, sq]

theorem chance_test (x : α) (y : β) :
    chance (fun w ↦ U.test w x y ≠ U.answer x y) ≤ 1/9 := by
  by_cases h : U.accepts x y
  · have h3 : ∀ a b : ZMod 3, a^2 + b^2 - a^2*b^2 ≠ 1 → a = 0 ∧ b = 0 := by decide
    refine le_trans (chance_mono ?_) ((chance_indep (fun a ↦ U.form a x y = 0)
      (fun a ↦ U.form a x y = 0)).le.trans ?_)
    · intro w hw
      rw [test_apply, answer, ite_eq_left h] at hw
      exact h3 _ _ hw
    · rw [U.chance_form_zero h]
      norm_num
  · rw [chance_false]
    · norm_num
    · intro w
      simp [test_apply, U.form_empty h, answer, h]

theorem test_error (x : α) (y : β) (t : ZMod 3) :
    chance (fun w ↦ U.test w x y ≠ t) ≤ 1/9 + flag (U.answer x y ≠ t) * (8/9) := by
  by_cases h : U.answer x y = t
  · rw [flag_false (not_not.mpr h), zero_mul, add_zero, ← h]
    exact U.chance_test x y
  · rw [flag_true h]
    exact (chance_le_one _).trans (by norm_num)

end Rectangles
end SparseCounting
