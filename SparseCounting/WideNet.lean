import SparseCounting.WideCycloBiCost

/-!
# Finite sums of trilinear monomials

A term records the coordinate used on each leg. Repeated coordinates
implement sharing. A substitution identity can be proved one coefficient
at a time, then used on unrestricted vectors.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide
open Cyclo

structure Net where
  X : Type
  Y : Type
  Z : Type
  I : Type
  fx : Fintype X
  fy : Fintype Y
  fz : Fintype Z
  fi : Fintype I
  x : I → X
  y : I → Y
  z : I → Z

attribute [instance] Net.fx Net.fy Net.fz Net.fi

namespace Net
variable {R : Type*} [CommRing R] (T : Net)

def eval (x : T.X → R) (y : T.Y → R) (z : T.Z → R) :=
  ∑ i, x (T.x i) * y (T.y i) * z (T.z i)

def unit {J : Type} (j i : J) : R := by classical exact if i = j then 1 else 0

def coeff (R : Type*) [CommRing R] (i : T.X) (j : T.Y) (k : T.Z) : R :=
  T.eval (unit i) (unit j) (unit k)

def sub {A B D : Type} (x : T.X → A → R) (y : T.Y → B → R) (z : T.Z → D → R)
    (a : A) (b : B) (d : D) :=
  T.eval (fun i ↦ x i a) (fun j ↦ y j b) (fun k ↦ z k d)

theorem expand {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
    (x : T.X → A → R) (y : T.Y → B → R) (z : T.Z → D → R)
    (u : A → R) (v : B → R) (w : D → R) :
    T.eval (applyMat x u) (applyMat y v) (applyMat z w) =
      ∑ a, ∑ b, ∑ d, T.sub x y z a b d * u a * v b * w d := by
  have ht (f : A → R) (h : B → R) (l : D → R) :
      (∑ i, f i)*(∑ j, h j)*(∑ k, l k) = ∑ i, ∑ j, ∑ k, f i*h j*l k := by
    rw [Finset.sum_mul_sum]
    simp only [sum_mul]
    simp only [mul_sum]
  unfold eval applyMat
  simp_rw [ht]
  simp only [sub,eval,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl (fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_)
  ring

theorem expand_coeff (u : T.X → R) (v : T.Y → R) (w : T.Z → R) :
    T.eval u v w = ∑ a, ∑ b, ∑ d, T.coeff R a b d * u a * v b * w d := by
  have hu {A : Type} [Fintype A] (x : A → R) :
      applyMat (fun i j ↦ unit j i) x = x := by
    classical
    funext i
    simp [applyMat,unit]
  have hh := T.expand (fun i j ↦ unit j i) (fun i j ↦ unit j i)
    (fun i j ↦ unit j i) u v w
  rw [hu,hu,hu] at hh
  exact hh

variable {T U : Net} {g : R}

theorem all_inputs {A : T.X → U.X → R} {B : T.Y → U.Y → R} {D : T.Z → U.Z → R}
    (he : ∀ i j k, T.sub A B D i j k = g * U.coeff R i j k)
    (x : U.X → R) (y : U.Y → R) (z : U.Z → R) :
    T.eval (applyMat A x) (applyMat B y) (applyMat D z) = g * U.eval x y z := by
  rw [T.expand,U.expand_coeff]
  simp only [he,mul_sum,mul_assoc]

abbrev prod (T U : Net) : Net where
  X := T.X × U.X
  Y := T.Y × U.Y
  Z := T.Z × U.Z
  I := T.I × U.I
  fx := inferInstance
  fy := inferInstance
  fz := inferInstance
  fi := inferInstance
  x i := (T.x i.1,U.x i.2)
  y i := (T.y i.1,U.y i.2)
  z i := (T.z i.1,U.z i.2)

theorem split_eval (x : T.X → R) (y : T.Y → R) (z : T.Z → R)
    (u : U.X → R) (v : U.Y → R) (w : U.Z → R) :
    (T.prod U).eval (fun i ↦ x i.1 * u i.2) (fun j ↦ y j.1 * v j.2)
      (fun k ↦ z k.1 * w k.2) = T.eval x y z * U.eval u v w := by
  unfold eval
  rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem split_coeff (R : Type*) [CommRing R]
    (i : (T.prod U).X) (j : (T.prod U).Y) (k : (T.prod U).Z) :
    (T.prod U).coeff R i j k = T.coeff R i.1 j.1 k.1 * U.coeff R i.2 j.2 k.2 := by
  classical
  have he {A B : Type} (p : A × B) :
      (unit p : A × B → R) = fun t ↦ unit p.1 t.1 * unit p.2 t.2 := by
    funext t
    simp [unit,Prod.ext_iff,ite_and]; split_ifs <;> simp_all
  unfold coeff
  rw [he,he,he]
  exact split_eval _ _ _ _ _ _

end Net
end SparseCounting.Wide
