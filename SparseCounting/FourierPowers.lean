import SparseCounting.Williams
import SparseCounting.CharacterRank

/-!
# Tensor powers of character tables

One-coordinate inputs separate the columns of every tensor power.
For a nontrivial group the logarithm of the order of its nth power is
at least n, as required by the existing rank reductions.
-/

noncomputable section
open Matrix Finset
namespace SparseCounting
namespace Fourier
variable {α β K : Type} [Fintype α] [Fintype β] [Field K] [AddCommGroup α]
  {T : Matrix α β K}

theorem IsCharacterTable.tensor (ht : IsCharacterTable T) (n : ℕ) :
    IsCharacterTable (tensorTable T n) := by
  obtain ⟨e,he⟩ := ht.columns
  have hz (y : β) : T 0 y = 1 := (he _ _).trans (e y).map_zero_eq_one
  have ha (x u : α) (y : β) : T (x+u) y = T x y * T u y := by
    rw [he,he,he,AddChar.map_add_eq_mul]
  refine of_columns ?_ ?_ ?_ ?_ ?_
  · simp [ht.square]
  · simpa using pow_ne_zero n ht.invertible
  · intro y
    simp [tensorTable,hz]
  · intro x u y
    simp only [tensorTable,of_apply,Pi.add_apply,ha,prod_mul_distrib]
  · intro y z hy
    funext i
    apply e.injective
    apply AddChar.ext
    intro x
    let u (j : Fin n) := if j = i then x else 0
    have hs (v : Fin n → β) : tensorTable T n u v = e (v i) x := by
      rw [tensorTable,of_apply,Fintype.prod_eq_single i]
      · simp [u,he]
      · intro j hj
        simp [u,hj,hz]
    exact (hs y).symm.trans ((hy u).trans (hs z))

omit [AddCommGroup α] in
theorem log_power_order (hc : 2 ≤ Fintype.card α) (n : ℕ) :
    (n : ℝ) ≤ Real.logb 2 (Fintype.card (Fin n → α)) := by
  have hx : (1 : ℝ) ≤ Real.logb 2 (Fintype.card α) := by
    have hp : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr (by omega)
    rw [Real.le_logb_iff_rpow_le (by norm_num) hp,Real.rpow_one]
    exact_mod_cast hc
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.logb_pow]
  exact le_mul_of_one_le_right (by positivity) hx

theorem RectangleGeometry.tensor (geometry : RectangleGeometry) (ht : IsCharacterTable T)
    (hc : 2 ≤ Fintype.card α) : TensorRigidity T := by
  intro n a R ha hu h
  have hm := log_power_order hc n
  have hl := williams_uniform geometry (ht.tensor n) ha (hu.trans hm) h
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hm (show 0 ≤ a by linarith))).trans ?_
  linarith

end Fourier
end SparseCounting
