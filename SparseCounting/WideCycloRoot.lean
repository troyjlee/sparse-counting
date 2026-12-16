import SparseCounting.WideCycloMaps
import SparseCounting.WideWindowPoly
import SparseCounting.WideMonoid

/-!
# The one-coordinate polynomial root as a costed net relation

The source size is exactly the length of the convolution, even for
composite orders or after reduction in positive characteristic.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide

namespace Cyclo.BiCost

variable {I J A : Type*} [Fintype I] [Fintype J] [CommRing A] {z : A} {c : ℕ}

/-- A direct matrix-vector product with generated entries. -/
theorem dense (K : I → J → A) (hK : ∀ {S : Set A}, Ready S z → ∀ i j, Builds S {K i j} c) :
    BiCost z K (Fintype.card I * (Fintype.card J * (c+2))) := by
  constructor
  · exact fun hz x hx ↦ Builds.table (applyMat K x) fun i ↦
      Builds.sum (fun j ↦ K i j * x j) fun j ↦
        build_mul (hK hz i j) (Builds.single (n := 0) (hx j))
  · rw [mul_left_comm]
    exact fun hz y hy ↦ Builds.table (applyMat (fun j i ↦ K i j) y) fun j ↦
      Builds.sum (fun i ↦ K i j * y i) fun i ↦
        build_mul (hK hz i j) (Builds.single (n := 0) (hy i))

theorem short {q : ℕ} (K : I → J → A) (hq : 3 ≤ q) (hJ : Fintype.card J ≤ q)
    (hK : ∀ {S : Set A}, Ready S z → ∀ i j, Builds S {K i j} (coeffCost q)) :
    BiCost z K (Fintype.card I * q^8) := by
  refine (dense K hK).weaken (Nat.mul_le_mul_left _ ?_)
  refine (Nat.mul_le_mul_right _ hJ).trans ?_
  have hp : 0 < q := by omega
  have h₁ := Nat.le_self_pow (by decide : 2 ≠ 0) q
  have h₂ := Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)
  have h₃ : 14 ≤ q^5 := (by decide : 14 ≤ 3^5).trans (Nat.pow_le_pow_left hq _)
  calc
    _ = 6*q^3 + 4*q^2 + 4*q := by unfold coeffCost; ring
    _ ≤ 14*q^3 := by omega
    _ ≤ q^8 := by
      rw [show 8 = 5 + 3 by decide, pow_add]
      exact Nat.mul_le_mul_right _ h₃

end Cyclo.BiCost

namespace Net
open Cyclo Window

theorem points_coeff {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (R : Type*) [CommRing R] (p : X → Y → Z → Prop) (x : X) (y : Y) (z : Z)
    [Decidable (p x y z)] :
    (points p).coeff R x y z = if p x y z then 1 else 0 := by
  classical
  have hz (i : (points p).I) (hne : i.val ≠ (x,y,z)) :
      (unit x i.val.1 : R) * unit y i.val.2.1 * unit z i.val.2.2 = 0 := by
    unfold unit
    split_ifs with h₁ h₂ h₃ <;> simp
    exact (hne (Prod.ext h₁ (Prod.ext h₂ h₃))).elim
  unfold coeff eval
  split
  next h =>
    let a : (points p).I := ⟨(x,y,z), h⟩
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · change (unit x x : R) * unit y y * unit z z = 1
      simp [unit]
    · exact fun i _ hi ↦ hz i (fun he ↦ hi (Subtype.ext he))
  next h =>
    exact sum_eq_zero fun i _ ↦ hz i (fun he ↦ h (by
      have hh := i.property
      rw [he] at hh
      exact hh))

variable (R : Type*) [CommRing R] {a b q : ℕ}

private theorem eval_cost (hq : 3 ≤ q) {r : ℕ} (ha : a ≤ q) :
    BiCost (zeta R q) (fun (t : Fin r) (i : Fin a) ↦ (zeta R q^t.val)^i.val)
      (Fintype.card (Fin r) * q^8) := by
  refine BiCost.short _ hq (by simpa using ha) (fun hz t i ↦ ?_)
  rw [← pow_mul]
  have hp : 0 < q := by omega
  exact (build_periodic_pow hz hp (zeta_pow R hp) _).weaken (by unfold coeffCost; omega)

/-- Both input axes can have arbitrary positive lengths. -/
def convolutionMap (ha : 0 < a) (hb : 0 < b) (horder : 3 ≤ q) (hq : a+b-1 ≤ q) :
    Map (zeta R q) (D (a+b-1)) (poly (.Z a b)) (q : Ext R q) (q^8) where
  A t i := (zeta R q^t.val)^i.val
  B t j := (zeta R q^t.val)^j.val
  D t k := (basis q (a+b-1) (zeta R q) t.val).coeff k.val
  eqn i j k := by
    classical
    refine (tensor_fin R hq i j k.val).trans ?_
    unfold poly
    rw [points_coeff]
    by_cases h : k.val = i.val + j.val
    · rw [ite_eq_left h, ite_eq_left (show equation (.Z a b) i.val j.val k.val from h.symm), mul_one]
    · rw [ite_eq_right h, ite_eq_right (show ¬ equation (.Z a b) i.val j.val k.val from Ne.symm h), mul_zero]
  cx := eval_cost R horder (a := a) (r := a+b-1) (by omega)
  cy := eval_cost R horder (a := b) (r := a+b-1) (by omega)
  cz := BiCost.short _ horder (by exact (Fintype.card_fin (a+b-1)).le.trans hq)
    (fun hz t k ↦ basis_build hz hq t.isLt k.isLt)
  hx := by change Fintype.card (Fin a) ≤ Fintype.card (Fin (a+b-1)); simp; omega
  hy := by change Fintype.card (Fin b) ≤ Fintype.card (Fin (a+b-1)); simp; omega
  hz := le_rfl

theorem root {N q : ℕ} (hN : 2 ≤ N) (hq : 2*N-1 ≤ q) :
    (rules (zeta R q)).Rel (D (2*N-1)).kind (poly (.Z N N)).kind (q : Ext R q) (q^8) := by
  rw [two_mul] at hq ⊢
  exact rel_iff.mpr ⟨convolutionMap R (by omega) (by omega) (by omega) hq⟩

end Net
end SparseCounting.Wide
