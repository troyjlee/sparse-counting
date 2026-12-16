import SparseCounting.WideWindowShape

/-!
# The coefficient tensor of one unequal-window step

The shared coordinate has length a throughout. An ordinary sector
uses an input of length b and an output of length a+b−1. The switched
sector uses an input of length a+v−1 and an output of length v.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window

namespace Sector

variable (R : Type*) [CommRing R] {a b v c : ℕ}

def unit (x : Fin a) : Vec R a := fun i => if i = x then 1 else 0

def cell (h : Fin c) (x : Fin a) : Rows R c a := fun i =>
  if i = h then unit R x else 0

theorem ordinary (x : Fin a) (y : Fin b) (z : Fin (a+b-1)) :
    mul (unit R x) (unit R y) z = if x.val+y.val=z.val then 1 else 0 := by
  rw [mul_at,sum_eq_single x]
  · rw [sum_eq_single y]
    · simp [unit]
    · intro i _ hi
      simp [unit,hi]
    · simp
  · intro i _ hi
    simp [unit,hi]
  · simp

theorem switched (ha : 0 < a) (x : Fin a) (y : Fin (a+v-1)) (z : Fin v) :
    Window.switched (unit R x) (unit R y) z =
      if x.rev.val+z.val=y.val then 1 else 0 := by
  rw [switched_at ha,sum_eq_single x.rev]
  · simp [unit,Fin.ext_iff]
  · intro i _ hi
    have h : i.rev ≠ x := fun h => hi (by rw [← h,Fin.rev_rev])
    simp [unit,h]
  · simp

variable {R}

theorem source_eq (x : Fin a) (p : Rows R c b) :
    source (unit R x) p = ∑ h : Fin c, ∑ j : Fin b,
      p h j • cell R h (⟨x.val+j.val,by omega⟩ : Fin (a+b-1)) := by
  funext h k
  simp only [source,mul_at,sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_eq_single x,sum_eq_single h]
  · refine sum_congr rfl fun j _ => ?_
    simp [cell,unit,Fin.ext_iff,eq_comm]
  · intro i _ hi
    simp [cell,Ne.symm hi]
  · simp
  · intro i _ hi
    simp [unit,hi]
  · simp

end Sector

namespace Step

variable (e : Step) (R : Type*) [CommRing R]

def inDim : e.Index → ℕ := e.select e.b (e.a+e.v-1)
def outDim : e.Index → ℕ := e.select (e.a+e.b-1) e.v

def feed : (i : e.Index) → Fin (e.inDim i) → Inputs R e.a e.b e.v
  | some j, y => (Sector.cell R j y,0)
  | none, y => (0,Sector.unit R y)

def probe : (i : e.Index) → Fin (e.outDim i) → (Outputs R e.a e.b e.v →ₗ[R] R)
  | some j, z =>
    { toFun := fun p => p.1 j z
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  | none, z =>
    { toFun := fun p => p.2 z
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

/-- Polynomial-product coefficient before the shared coordinate reversal. -/
def raw (i : e.Index) (x : Fin e.a) (y z : ℕ) : R :=
  match i with
  | some _ => if x.val+y=z then 1 else 0
  | none => if x.rev.val+z=y then 1 else 0

theorem coefficient (i j : e.Index) (x : Fin e.a) (y : Fin (e.inDim i))
    (z : Fin (e.outDim j)) :
    e.probe R j z (target (Sector.unit R x) (e.feed R i y)) =
      if i=j then e.raw R i x y.val z.val else 0 := by
  cases i with
  | none =>
    cases j with
    | none =>
      rw [ite_eq_left rfl]
      exact Sector.switched R e.ha x y z
    | some j =>
      rw [ite_eq_right (by simp)]
      change Fin (e.a+e.b-1) at z
      change mul (Sector.unit R x) (0 : Vec R e.b) z = 0
      rw [mul_at]
      simp
  | some i =>
    cases j with
    | none =>
      rw [ite_eq_right (by simp)]
      change Fin e.v at z
      change Window.switched (Sector.unit R x) (0 : Vec R (e.a+e.v-1)) z = 0
      rw [switched_at e.ha]
      simp
    | some j =>
      change Fin e.b at y
      change Fin (e.a+e.b-1) at z
      change mul (Sector.unit R x) (Sector.cell R i y j) z = _
      by_cases h : i = j
      · subst j
        rw [ite_eq_left rfl,Sector.cell,ite_eq_left rfl]
        exact Sector.ordinary R x y z
      · rw [ite_eq_right (by simp [h]),Sector.cell,ite_eq_right (Ne.symm h),mul_at]
        simp

end Step
end SparseCounting.Wide.Window
