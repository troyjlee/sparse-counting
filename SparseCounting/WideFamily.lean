import SparseCounting.WideRename
import SparseCounting.WideWindowShape

/-!
# The diagonal, matrix, and indexed product tensors
-/

noncomputable section
namespace SparseCounting.Wide.Net
open Window

abbrev D (n : ℕ) := diag (Fin n)

abbrev mm (a b c : ℕ) : Net where
  X := Fin a × Fin b
  Y := Fin b × Fin c
  Z := Fin a × Fin c
  I := Fin a × Fin b × Fin c
  fx := inferInstance
  fy := inferInstance
  fz := inferInstance
  fi := inferInstance
  x i := (i.1,i.2.1)
  y i := i.2
  z i := (i.1,i.2.2)

def B : Leg → ℕ → Net
  | .X,n => mm 1 1 n
  | .Y,n => mm n 1 1
  | .Z,n => mm 1 n 1

abbrev pi {J : Type} [Fintype J] (f : J → Net) : Net := by
  classical
  exact {
    X := (j : J) → (f j).X
    Y := (j : J) → (f j).Y
    Z := (j : J) → (f j).Z
    I := (j : J) → (f j).I
    fx := inferInstance
    fy := inferInstance
    fz := inferInstance
    fi := inferInstance
    x := fun a j ↦ (f j).x (a j)
    y := fun a j ↦ (f j).y (a j)
    z := fun a j ↦ (f j).z (a j) }

end SparseCounting.Wide.Net
