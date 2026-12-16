import SparseCounting.WideWindowStep

/-!
# The typed children of a polynomial product node

A shape records the position of the polynomial result and the lengths
of the other two legs, in physical X,Y,Z order. The six orders specify
the shared leg, the leg being increased, and the result leg. A step
uses exactly the parameters of `degeneration`.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window

inductive Leg where
  | X | Y | Z
  deriving DecidableEq

inductive Shape where
  | X (y z : ℕ)
  | Y (x z : ℕ)
  | Z (x y : ℕ)
  deriving DecidableEq

def Shape.dim : Shape → Leg → ℕ
  | .X y z, .X => y+z-1
  | .X y _, .Y => y
  | .X _ z, .Z => z
  | .Y x _, .X => x
  | .Y x z, .Y => x+z-1
  | .Y _ z, .Z => z
  | .Z x _, .X => x
  | .Z _ y, .Y => y
  | .Z x y, .Z => x+y-1

inductive Orientation where
  | xyz | xzy | yxz | yzx | zxy | zyx
  deriving DecidableEq

namespace Orientation

def shared : Orientation → Leg
  | .xyz | .xzy => .X
  | .yxz | .yzx => .Y
  | .zxy | .zyx => .Z

def swap : Orientation → Orientation
  | .xyz => .xzy
  | .xzy => .xyz
  | .yxz => .yzx
  | .yzx => .yxz
  | .zxy => .zyx
  | .zyx => .zxy

def shape (o : Orientation) (a b : ℕ) : Shape :=
  match o with
  | .xyz => .Z a b
  | .xzy => .Y a b
  | .yxz => .Z b a
  | .yzx => .X a b
  | .zxy => .Y b a
  | .zyx => .X b a

end Orientation

structure Step where
  o : Orientation
  a : ℕ
  b : ℕ
  v : ℕ
  ha : 0 < a
  hb : 0 < b
  hv : 0 < v

namespace Step

variable (e : Step)
def c := copies e.a e.b e.v
def parent := e.o.shape e.a (e.b+1)
def ordinary := e.o.shape e.a e.b
def switched := e.o.swap.shape e.a e.v
def shared := e.o.shared

/-- There are c+1 ordinary children and a single switched child. -/
abbrev Index := Option (Fin (e.c+1))
def select {A : Type*} (x y : A) : e.Index → A
  | some _ => x
  | none => y
def child := e.select e.ordinary e.switched

theorem arity : Fintype.card e.Index = e.c+2 := by simp [Index]

theorem c_pos : 0 < e.c := Nat.add_pos_right _ e.hv

theorem dim_pos (i : Leg) :
    0 < e.parent.dim i ∧ 0 < e.ordinary.dim i ∧ 0 < e.switched.dim i := by
  have ha := e.ha
  have hb := e.hb
  have hv := e.hv
  unfold parent ordinary switched
  cases e.o <;> cases i <;> simp only [Orientation.swap,Orientation.shape,Shape.dim] <;> omega

theorem shared_dims :
    e.parent.dim e.shared = e.a ∧ e.ordinary.dim e.shared = e.a ∧
      e.switched.dim e.shared = e.a := by
  unfold parent ordinary switched shared
  cases e.o <;> exact ⟨rfl,rfl,rfl⟩

theorem unshared_dims {i : Leg} (hi : i ≠ e.shared) :
    (e.c+1) * e.ordinary.dim i + e.switched.dim i = e.c * e.parent.dim i := by
  obtain ⟨hx,hy⟩ := dimensions e.a e.b e.v e.ha
  have ha := e.ha
  have h1 : e.a+(e.b+1)-1 = e.a+e.b-1+1 := by omega
  have h2 : e.b+1+e.a-1 = e.a+e.b-1+1 := by omega
  revert hi
  unfold parent ordinary switched shared c copies
  cases e.o <;> cases i <;>
    simp only [Orientation.shared,Orientation.shape,Orientation.swap,Shape.dim,
      h1,h2,add_comm e.b e.a,add_comm e.v e.a] <;>
    intro hi <;> first | contradiction | exact hx | exact hy

theorem z_increment (h : e.shared ≠ .Z) :
    e.ordinary.dim .Z + e.switched.dim .Z = e.c ∧
    e.parent.dim .Z = e.ordinary.dim .Z + 1 := by
  have ha := e.ha
  revert h
  unfold parent ordinary switched c copies shared
  cases e.o <;> simp [Orientation.shared,Orientation.shape,Orientation.swap,Shape.dim] <;> omega

theorem sum_select {A : Type*} [AddCommMonoid A] (x y : A) :
    ∑ i : e.Index, e.select x y i = (e.c+1) • x + y := by
  rw [Fintype.sum_option]
  simp [select,add_comm]

theorem child_total {i : Leg} (hi : i ≠ e.shared) :
    ∑ j : e.Index, (e.child j).dim i = e.c * e.parent.dim i := by
  have he (j : e.Index) : (e.child j).dim i =
      e.select (e.ordinary.dim i) (e.switched.dim i) j := by cases j <;> rfl
  simp_rw [he]
  rw [sum_select,smul_eq_mul,unshared_dims e hi]

theorem child_shared (j : e.Index) : (e.child j).dim e.shared = e.parent.dim e.shared := by
  rw [e.shared_dims.1]
  cases j with
  | none => exact e.shared_dims.2.2
  | some _ => exact e.shared_dims.2.1

end Step
end SparseCounting.Wide.Window
