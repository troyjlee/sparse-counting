import SparseCounting.WideWindowGrouping

/-!
# Physical axes of the node coefficient identity

The polynomial-product tensor is written in the actual X,Y,Z order.
Coordinates x,y,z in a local window are ordered by the shared leg,
the growing operand and the polynomial result. The switched child
moves the polynomial result to the growing leg.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window

/-- Trilinear coefficients, on the coordinate ranges given by `Shape.dim`. -/
def Shape.tensor (s : Shape) (R : Type*) [CommRing R] (p : Leg → ℕ) : R :=
  match s with
  | .X _ _ => if p .Y + p .Z = p .X then 1 else 0
  | .Y _ _ => if p .X + p .Z = p .Y then 1 else 0
  | .Z _ _ => if p .X + p .Y = p .Z then 1 else 0

def Orientation.place (o : Orientation) (x y z : ℕ) : Leg → ℕ :=
  match o with
  | .xyz => fun | .X => x | .Y => y | .Z => z
  | .xzy => fun | .X => x | .Y => z | .Z => y
  | .yxz => fun | .X => y | .Y => x | .Z => z
  | .yzx => fun | .X => z | .Y => x | .Z => y
  | .zxy => fun | .X => y | .Y => z | .Z => x
  | .zyx => fun | .X => z | .Y => y | .Z => x

namespace Step
variable (e : Step) (R : Type*) [CommRing R]

theorem parent_dims (d : Leg) :
    e.parent.dim d = e.o.place e.a (e.b+1) (e.a+(e.b+1)-1) d := by
  unfold parent
  cases e.o <;> cases d <;> simp [Orientation.shape,Shape.dim,Orientation.place,add_comm]

theorem child_dims (i : e.Index) (d : Leg) :
    (e.child i).dim d = e.o.place e.a (e.inDim i) (e.outDim i) d := by
  cases i <;>
    simp only [child,inDim,outDim,select,ordinary,switched] <;>
    cases e.o <;> cases d <;>
    simp [Orientation.shape,Shape.dim,Orientation.place,Orientation.swap,add_comm]

theorem parent_tensor (x y z : ℕ) :
    e.parent.tensor R (e.o.place x y z) = if x+y=z then 1 else 0 := by
  unfold parent
  cases e.o <;> simp [Orientation.shape,Shape.tensor,Orientation.place,add_comm] <;> rfl

theorem child_tensor (i : e.Index) (x : Fin e.a) (y z : ℕ) :
    e.childCoeff R i x y z = (e.child i).tensor R (e.o.place x.val y z) := by
  cases i <;> simp only [childCoeff,child,select,ordinary,switched] <;>
    cases e.o <;> simp [Orientation.shape,Shape.tensor,Orientation.place,Orientation.swap,add_comm] <;> rfl

theorem children_tensor {n : e.Index → ℕ} (x : e.Xs n)
    (y : e.Inputs n) (z : e.Outputs n) :
    e.children R x y z = ∏ i : e.Index, ∏ j : Fin (n i),
      (e.child i).tensor R (e.o.place (x ⟨i,j⟩).val (y ⟨i,j⟩).val (z ⟨i,j⟩).val) := by
  simp only [children,child_tensor]

/-- Each entry is a contraction with the untwisted physical parent tensor.
The input and output weights act on separate physical legs. -/
theorem entry_tensor (r t : R) (i j : e.Index) (x : Fin e.a)
    (y : Fin (e.inDim i)) (z : Fin (e.outDim j)) :
    e.entry r t i j x y z =
      ∑ h : Fin e.c, ∑ k : Fin (e.b+1), ∑ l : Fin (e.a+(e.b+1)-1),
        e.inWeight r i y h k * e.outWeight t j z h l *
          e.parent.tensor R (e.o.place x.val k.val l.val) := by
  unfold entry
  refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
  let u : Fin (e.a+(e.b+1)-1) := ⟨x.val+k.val,by omega⟩
  rw [sum_eq_single u]
  · rw [parent_tensor,ite_eq_left rfl,mul_one]
  · intro l _ hl
    have hn : x.val + k.val ≠ l.val := fun he => hl (Fin.ext he.symm)
    rw [parent_tensor,ite_eq_right hn,mul_zero]
  · simp

end Step
end SparseCounting.Wide.Window
