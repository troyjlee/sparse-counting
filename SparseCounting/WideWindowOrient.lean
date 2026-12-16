import SparseCounting.WideFamily

/-!
# Permutation of the three physical tensor axes
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Net
open Window

abbrev swapXY (T : Net) : Net :=
  ⟨T.Y,T.X,T.Z,T.I,T.fy,T.fx,T.fz,T.fi,T.y,T.x,T.z⟩

abbrev swapYZ (T : Net) : Net :=
  ⟨T.X,T.Z,T.Y,T.I,T.fx,T.fz,T.fy,T.fi,T.x,T.z,T.y⟩

/-- Local coordinates are in shared, growing, result order. -/
def orient (o : Orientation) (T : Net) : Net :=
  match o with
  | .xyz => T
  | .xzy => T.swapYZ
  | .yxz => T.swapXY
  | .yzx => T.swapYZ.swapXY
  | .zxy => T.swapXY.swapYZ
  | .zyx => T.swapXY.swapYZ.swapXY

variable {R : Type*} [CommRing R] {T U : Net} {r g : R} {P : ℕ}

theorem eval_swapXY (T : Net) (x : T.X → R) (y : T.Y → R) (z : T.Z → R) :
    T.swapXY.eval y x z = T.eval x y z := by
  unfold eval
  exact sum_congr rfl fun i _ => congrArg (· * z (T.z i)) (mul_comm _ _)

theorem eval_swapYZ (T : Net) (x : T.X → R) (y : T.Y → R) (z : T.Z → R) :
    T.swapYZ.eval x z y = T.eval x y z := by
  unfold eval
  exact sum_congr rfl fun i _ => mul_right_comm _ _ _

def Map.swapXY (f : Map r T U g P) : Map r T.swapXY U.swapXY g P where
  A := f.B
  B := f.A
  D := f.D
  eqn i j k := by
    unfold sub coeff
    rw [eval_swapXY,eval_swapXY]
    exact f.eqn j i k
  cx := f.cy
  cy := f.cx
  cz := f.cz
  hx := f.hy
  hy := f.hx
  hz := f.hz

def Map.swapYZ (f : Map r T U g P) : Map r T.swapYZ U.swapYZ g P where
  A := f.A
  B := f.D
  D := f.B
  eqn i j k := by
    unfold sub coeff
    rw [eval_swapYZ,eval_swapYZ]
    exact f.eqn i k j
  cx := f.cx
  cy := f.cz
  cz := f.cy
  hx := f.hx
  hy := f.hz
  hz := f.hy

def Map.orient (f : Map r T U g P) (o : Orientation) :
    Map r (Net.orient o T) (Net.orient o U) g P := by
  cases o with
  | xyz => exact f
  | xzy => exact f.swapYZ
  | yxz => exact f.swapXY
  | yzx => exact f.swapYZ.swapXY
  | zxy => exact f.swapXY.swapYZ
  | zyx => exact f.swapXY.swapYZ.swapXY

def Rename.swapXY (f : Rename T U) : Rename T.swapXY U.swapXY :=
  ⟨f.y,f.x,f.z,f.i,f.hy,f.hx,f.hz⟩

def Rename.swapYZ (f : Rename T U) : Rename T.swapYZ U.swapYZ :=
  ⟨f.x,f.z,f.y,f.i,f.hx,f.hz,f.hy⟩

def Rename.orient (f : Rename T U) (o : Orientation) :
    Rename (Net.orient o T) (Net.orient o U) := by
  cases o with
  | xyz => exact f
  | xzy => exact f.swapYZ
  | yxz => exact f.swapXY
  | yzx => exact f.swapYZ.swapXY
  | zxy => exact f.swapXY.swapYZ
  | zyx => exact f.swapXY.swapYZ.swapXY

theorem orient_prod (o : Orientation) (T U : Net) :
    orient o (T.prod U) = (orient o T).prod (orient o U) := by cases o <;> rfl

theorem orient_pi {J : Type} [Fintype J] (o : Orientation) (f : J → Net) :
    orient o (pi f) = pi (fun j => orient o (f j)) := by cases o <;> rfl

theorem orient_diag (o : Orientation) (I : Type) [Fintype I] :
    orient o (diag I) = diag I := by cases o <;> rfl

theorem orient_swap (o : Orientation) (T : Net) :
    orient o (swapYZ T) = orient o.swap T := by cases o <;> rfl

end SparseCounting.Wide.Net
