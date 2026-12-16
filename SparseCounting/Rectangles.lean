import Mathlib.Algebra.Field.ZMod
import SparseCounting.Vote
import SparseCounting.FiniteTests

/-!
# A linear form on rectangle indicators over the three-element field
-/

noncomputable section
open Matrix Finset
namespace SparseCounting

structure Rectangles (α β : Type) (k : ℕ) where
  left : Fin k → α → Bool
  right : Fin k → β → Bool

namespace Rectangles
variable {α β : Type} {k : ℕ} (U : Rectangles α β k)

def hit (i : Fin k) (x : α) (y : β) := U.left i x && U.right i y

def accepts (x : α) (y : β) : Prop := ∃ i, U.hit i x y = true

open scoped Classical in
def answer (x : α) (y : β) : ZMod 3 := if U.accepts x y then 1 else 0

abbrev Coeffs (k : ℕ) := Fin k → ZMod 3

def form (a : Coeffs k) : Matrix α β (ZMod 3) :=
  Matrix.of fun x y ↦ ∑ i, if U.hit i x y then a i else 0

theorem rank_form [Fintype β] (a : Coeffs k) : (U.form a).rank ≤ k := by
  refine (rank_terms _ (fun x i ↦ a i * bit (ZMod 3) (U.left i x))
    (fun i y ↦ bit (ZMod 3) (U.right i y)) ?_).trans_eq (Fintype.card_fin _)
  intro x y
  rw [form,of_apply]
  apply sum_congr rfl
  intro i _
  cases hl : U.left i x <;> cases hr : U.right i y <;> simp [hit,hl,hr,bit]

theorem form_empty {x : α} {y : β} (h : ¬ U.accepts x y) (a : Coeffs k) :
    U.form a x y = 0 := by
  have hz (i) : U.hit i x y ≠ true := fun hi ↦ h ⟨i,hi⟩
  simp [form,hz]

theorem form_translate {x : α} {y : β} {i : Fin k} (hi : U.hit i x y = true)
    (a : Coeffs k) (z : ZMod 3) :
    U.form (a + Pi.single i z) x y = U.form a x y + z := by
  have ht (j : Fin k) : (if U.hit j x y then (a + Pi.single i z : Coeffs k) j else 0) =
      (if U.hit j x y then a j else 0) + if j = i then z else 0 := by
    by_cases h : j = i
    · subst j
      simp [hi]
    · simp [h]
  simp only [form, of_apply, ht, sum_add_distrib, Fintype.sum_ite_eq']

theorem chance_form_zero {x : α} {y : β} (h : U.accepts x y) :
    chance (fun a ↦ U.form a x y = 0) = 1/3 := by
  obtain ⟨i,hi⟩ := h
  have hc (z : ZMod 3) : chance (fun a ↦ U.form a x y = z) =
      chance (fun a ↦ U.form a x y = 0) := by
    rw [← chance_equiv (Equiv.addRight (Pi.single i z : Coeffs k)) (fun a ↦ U.form a x y = z)]
    simp only [Equiv.coe_addRight, U.form_translate hi, add_eq_right]
  let g (z : ZMod 3) (a : Coeffs k) := flag (U.form a x y = z)
  have hs (a : Coeffs k) : ∑ z, g z a = 1 := by
    rw [Fintype.sum_eq_single (U.form a x y)]
    · exact flag_true rfl
    · exact fun z hz ↦ flag_false (Ne.symm hz)
  have he : ∑ z, chance (fun a ↦ U.form a x y = z) = 1 := by
    change ∑ z, avg (g z) = 1
    rw [← avg_sum]
    simp only [hs,avg_const]
  simp only [hc, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat] at he
  linarith

end Rectangles
end SparseCounting
