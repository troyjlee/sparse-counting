import SparseCounting.WideMonoid
import SparseCounting.WideScheme

/-!
# From a trilinear restriction to a batched matrix scheme

Flatten each plane in batch, row, column order. The first two legs
encode the inputs. Pairing against a unit vector on the third leg
recovers each output of the transposed decoding map.
-/

noncomputable section
namespace SparseCounting.Wide.Net
open Cyclo Finset
variable {R : Type*} [CommRing R] {C : Set R} {r g : R}
  {k l a b d n m w P : ℕ}

private abbrev Coord (k n m : ℕ) := Fin k × Fin n × Fin m

private theorem card_coord (k n m : ℕ) :
    Fintype.card (Coord k n m) = Fintype.card (Fin k) * n * m := by
  simp [Coord, mul_assoc]

private def flat (x : Axis.Plane R (Fin k) n m) (i : Coord k n m) :=
  x i.1 i.2.1 i.2.2

private def onPlane (A : Coord l a b → Coord k n m → R) :
    Axis.Plane R (Fin k) n m →ₗ[R] Axis.Plane R (Fin l) a b where
  toFun x i := Matrix.of fun j t ↦ applyMat A (flat x) (i,j,t)
  map_add' x y := by
    funext i
    ext j t
    exact congrFun ((applyLinear A).map_add (flat x) (flat y)) (i,j,t)
  map_smul' u x := by
    funext i
    ext j t
    exact congrFun ((applyLinear A).map_smul u (flat x)) (i,j,t)

private theorem plane_cost {A : Coord l a b → Coord k n m → R}
    (hr : r ∈ C) (h : BiCost r A P) : Axis.Cost C (onPlane A) P := by
  intro S x hs hx
  exact h.push (.inl (hs hr)) (flat x) fun j ↦ hx _ ⟨j,rfl⟩

private theorem matrix_pairing (x : Axis.Plane R (Fin k) n m)
    (y : Axis.Plane R (Fin k) m w) (z : Coord k n w → R) :
    ((D k).prod (mm n m w)).eval (flat x) (flat y) z =
      ∑ i, z i * flat (Axis.mul x y) i := by
  change (∑ t : Fin k × Fin n × Fin m × Fin w,
    x t.1 t.2.1 t.2.2.1 * y t.1 t.2.2.1 t.2.2.2 * z (t.1,t.2.1,t.2.2.2)) = _
  simp only [Fintype.sum_prod_type, flat, Axis.mul, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem apply_unit {I J : Type} [Fintype J] (A : I → J → R) (j : J) :
    applyMat A (unit j) = fun i ↦ A i j := by
  classical
  funext i
  simp [applyMat, unit]

private theorem pair_unit {I : Type} [Fintype I] (v : I → R) (j : I) :
    (∑ i, unit j i * v i) = v j := by
  classical
  simp [unit]

private theorem matrix_correct
    (f : Map r ((D l).prod (mm a b d)) ((D k).prod (mm n m w)) g P)
    (x : Axis.Plane R (Fin k) n m) (y : Axis.Plane R (Fin k) m w) :
    onPlane (fun j i ↦ f.D i j) (Axis.mul (onPlane f.A x) (onPlane f.B y)) =
      g • Axis.mul x y := by
  funext i
  ext j t
  have h := all_inputs f.eqn (flat x) (flat y) (unit (i,j,t))
  change ((D l).prod (mm a b d)).eval (flat (onPlane f.A x)) (flat (onPlane f.B y))
    (applyMat f.D (unit (i,j,t))) = _ at h
  rw [matrix_pairing, matrix_pairing, apply_unit, pair_unit] at h
  exact h

/-- Decode the third leg by transposition, with its original cost bound. -/
theorem scheme_of_rel (hr : r ∈ C)
    (h : (rules r).Rel ((D l).kind * (mm a b d).kind)
      ((D k).kind * (mm n m w).kind) g P) :
    Nonempty (Axis.Scheme C (Fin k) (Fin l) a b d n m w g P) := by
  rw [← kind_prod, ← kind_prod] at h
  obtain ⟨f⟩ := rel_iff.mp h
  exact ⟨{
    left := onPlane f.A
    right := onPlane f.B
    post := onPlane (fun j i ↦ f.D i j)
    correct := matrix_correct f
    costA := by rw [← card_coord]; exact plane_cost hr f.cx
    costB := by rw [← card_coord]; exact plane_cost hr f.cy
    costZ := by rw [← card_coord]; exact plane_cost hr f.cz.transpose
    fitA := by rw [← card_coord, ← card_coord]; exact f.hx
    fitB := by rw [← card_coord, ← card_coord]; exact f.hy
    fitZ := by rw [← card_coord, ← card_coord]; exact f.hz }⟩

end SparseCounting.Wide.Net
