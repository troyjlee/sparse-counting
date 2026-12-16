import SparseCounting.CharacterValues

/-!
# Orthogonality and the inverse over the original field
-/

noncomputable section
open Matrix Finset
namespace SparseCounting
namespace Fourier
variable {α β K : Type} [Fintype α] [Fintype β] [AddCommGroup α] [Field K]
  {T : Matrix α β K}

theorem IsCharacterTable.row_add (ht : IsCharacterTable T) (x u : α) (y : β) :
    T (x+u) y = T x y * T u y := by
  obtain ⟨e,he⟩ := ht.columns
  rw [he,he,he,AddChar.map_add_eq_mul]

theorem IsCharacterTable.entry_ne (ht : IsCharacterTable T) (x : α) (y : β) : T x y ≠ 0 := by
  intro h
  have he := ht.entry_pow x y
  rw [h,zero_pow Fintype.card_ne_zero] at he
  exact zero_ne_one he

theorem IsCharacterTable.inverse [DecidableEq α] [DecidableEq β] (ht : IsCharacterTable T) :
    ∃ U : Matrix β α K, T * U = 1 ∧ U * T = 1 := by
  classical
  let U := Matrix.of fun y x ↦ T (-x) y / (Fintype.card α : K)
  obtain ⟨e,he⟩ := ht.columns
  have hu : U * T = 1 := by
    ext y z
    calc
      _ = (∑ x, (e z - e y) x) / (Fintype.card α : K) := by
        rw [Matrix.mul_apply, sum_div]
        apply sum_congr rfl
        intro x _
        rw [AddChar.sub_apply,← he,← he]
        simp only [U,of_apply]
        ring
      _ = _ := by
        rw [AddChar.sum_eq_ite, Matrix.one_apply]
        by_cases h : y = z
        · simp [h,ht.invertible]
        · simp [sub_eq_zero,h,Ne.symm h]
  exact ⟨U,(Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq ht.square)).mp hu,hu⟩

end Fourier
end SparseCounting
