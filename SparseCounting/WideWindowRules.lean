import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Algebraic rules for scaled tensor restrictions

The objects, scales and overheads compose by multiplication,
multiplication and addition, respectively. Only the objects and
scales need commutative monoid structures.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window

structure Rules (A : Type*) (R : Type*) [CommMonoid A] [CommMonoid R] where
  Rel : A → A → R → ℕ → Prop
  refl (a : A) : Rel a a 1 0
  tensor {a b c d : A} {r s : R} {m n : ℕ} :
    Rel a b r m → Rel c d s n → Rel (a*c) (b*d) (r*s) (m+n)
  trans {a b c : A} {r s : R} {m n : ℕ} :
    Rel a b r m → Rel b c s n → Rel a c (r*s) (m+n)

namespace Rules

variable {A : Type*} {R : Type*} [CommMonoid A] [CommMonoid R] (L : Rules A R)

theorem prod {I : Type*} [Fintype I] {x y : I → A} {r : I → R} {m : I → ℕ}
    (h : ∀ i, L.Rel (x i) (y i) (r i) (m i)) :
    L.Rel (∏ i, x i) (∏ i, y i) (∏ i, r i) (∑ i, m i) := by
  classical
  suffices ∀ D : Finset I, L.Rel (∏ i ∈ D, x i) (∏ i ∈ D, y i)
      (∏ i ∈ D, r i) (∑ i ∈ D, m i) from this univ
  intro D
  induction D using Finset.induction_on with
  | empty => simpa only [prod_empty,sum_empty] using L.refl 1
  | @insert i D hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact L.tensor (h i) ih

theorem keep {a b : A} {r : R} {m : ℕ} (h : L.Rel a b r m) (c : A) :
    L.Rel (a*c) (b*c) r m := by
  simpa only [mul_one,add_zero] using L.tensor h (L.refl c)

theorem join {a b d h x y z : A} {r s : R} {m n : ℕ}
    (h₁ : L.Rel (a*d) (b*h) r m) (h₂ : L.Rel (b*x) (z*y) s n) :
    L.Rel (a*(d*x)) (z*(h*y)) (r*s) (m+n) := by
  have hleft := L.keep h₁ x
  have hright := L.keep h₂ h
  rw [mul_assoc a,mul_right_comm b] at hleft
  rw [mul_right_comm z,mul_assoc z] at hright
  exact L.trans hleft hright

end Rules
end SparseCounting.Wide.Window
