import SparseCounting.FourierPowers

/-!
# The binary character table

Use the additive structure of Fin 2 locally on Bool. In the binary
encoding its addition is XOR and the first tensor power is the
two by two sign table.
-/

noncomputable section
open Matrix Finset
namespace SparseCounting
namespace Fourier
variable {K : Type} [Field K]

def binaryTable (K : Type) [Field K] : Matrix Bool Bool K :=
  Matrix.of fun x y ↦ if x && y then -1 else 1

theorem binary_power (K : Type) [Field K] (n : ℕ) :
    tensorTable (binaryTable K) n = walsh K n := by
  ext x y
  rw [walsh_product]
  rfl

theorem binary_character (h2 : (2 : K) ≠ 0) :
    let _ : AddCommGroup Bool := finTwoEquiv.symm.addCommGroup
    IsCharacterTable (binaryTable K) := by
  let _ : AddCommGroup Bool := finTwoEquiv.symm.addCommGroup
  have h0 : (0 : Bool) = false := by decide
  have ha : ∀ x y : Bool, x+y = (x ^^ y) := by decide
  have hm : (-1 : K) ≠ 1 := by
    intro h
    apply h2
    calc
      (2 : K) = 1+1 := one_add_one_eq_two.symm
      _ = -1+1 := by rw [h]
      _ = 0 := neg_add_cancel _
  refine of_columns rfl (by simpa using h2) ?_ ?_ ?_
  · intro y
    rw [h0]
    rfl
  · intro x u y
    rw [ha]
    cases x <;> cases u <;> cases y <;> simp [binaryTable]
  · intro y z he
    have := he true
    cases y <;> cases z <;> simp_all [binaryTable, Ne.symm hm]

theorem RectangleGeometry.walsh (geometry : RectangleGeometry) (h2 : (2 : K) ≠ 0) :
    WalshRigidity K := by
  let _ : AddCommGroup Bool := finTwoEquiv.symm.addCommGroup
  have ht : IsCharacterTable (binaryTable K) := binary_character h2
  intro n a R ha hu h
  rw [← binary_power] at h
  exact geometry.tensor ht (by simp) n a R ha hu h

end Fourier
end SparseCounting
