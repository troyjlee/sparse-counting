import SparseCounting.FourierPowers
import SparseCounting.CharacteristicTwo

/-!
# The ternary character table in characteristic two
-/

noncomputable section
open Matrix
namespace SparseCounting
namespace Fourier
variable {K : Type} [Field K] {ζ : K}

theorem cube_reduce (hz : ζ^3 = 1) (j : ℕ) : ζ^(j%3) = ζ^j := by
  calc
    _ = ζ^(j%3 + 3*(j/3)) := by rw [pow_add,pow_mul,hz,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem trit_injective (hz : ζ^3 = 1) (hn : ζ ≠ 1) :
    Function.Injective (fun j : Trit ↦ ζ^j.val) := by
  have h0 : ζ ≠ 0 := by intro h; simp [h] at hz
  have h1 : ζ^2 ≠ 1 := by
    intro h
    rw [pow_succ,h,one_mul] at hz
    exact hn hz
  have h2 : ζ^2 ≠ ζ := by
    rw [sq]
    exact fun h ↦ hn (mul_left_cancel₀ h0 (h.trans (mul_one ζ).symm))
  intro i j he
  fin_cases i <;> fin_cases j <;>
    first | rfl | norm_num [hn,Ne.symm hn,h1,Ne.symm h1,h2,Ne.symm h2] at he

theorem ternary_character [CharP K 2] (hz : ζ^3 = 1) (hn : ζ ≠ 1) :
    IsCharacterTable (tritTable ζ) := by
  refine of_columns rfl ?_ ?_ ?_ ?_
  · rw [show Fintype.card Trit = 3 from Fintype.card_fin _]
    exact fun h ↦ (by decide : ¬ 2 ∣ 3) ((CharP.cast_eq_zero_iff K 2 3).mp h)
  · intro y
    simp [tritTable]
  · intro x u y
    simp only [tritTable,of_apply,Fin.val_add]
    rw [pow_mul,cube_reduce hz,← pow_mul,add_mul,pow_add]
  · intro y z he
    apply trit_injective hz hn
    simpa [tritTable] using he 1

theorem RectangleGeometry.ternary (geometry : RectangleGeometry) (K : Type) [Field K]
    [CharP K 2] : TernaryRigidity K := by
  intro ζ hz hn
  exact geometry.tensor (ternary_character hz hn) (by simp [Trit])

end Fourier
end SparseCounting
