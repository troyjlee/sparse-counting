import SparseCounting.WideWindowIsolate
import SparseCounting.WideTypeCount

/-!
# Permuting each separated word to the same tensor

The shared permutation depends only on its own label. It reverses
exactly the coordinates in the switched sector. All three maps are
honest equivalences of finite coordinate sets.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window.Step
open TypeCount

variable (e : Step) (R : Type*) [CommRing R] {m : ℕ} {n : e.Index → ℕ}

abbrev Slots (n : e.Index → ℕ) := Σ i : e.Index, Fin (n i)
abbrev Xs (n : e.Index → ℕ) := e.Slots n → Fin e.a
abbrev Inputs (n : e.Index → ℕ) := (p : e.Slots n) → Fin (e.inDim p.1)
abbrev Outputs (n : e.Index → ℕ) := (p : e.Slots n) → Fin (e.outDim p.1)

def words (m : ℕ) (n : e.Index → ℕ) : Word m n ↪ (Fin m → e.Index) :=
  Function.Embedding.subtype _

def flip : e.Index → Equiv.Perm (Fin e.a)
  | some _ => Equiv.refl _
  | none => Fin.revPerm

def arrangeX (w : Word m n) : e.Xs n ≃ (Fin m → Fin e.a) :=
  Equiv.piCongr (grouping w) (fun p => e.flip p.1)

def arrange (w : Word m n) (d : e.Index → ℕ) :
    ((p : e.Slots n) → Fin (d p.1)) ≃ ((j : Fin m) → Fin (d (w.val j))) :=
  Equiv.piCongr (grouping w) fun p => finCongr (congrArg d (grouping_symbol w p.1 p.2).symm)

theorem arrange_val (w : Word m n) (d : e.Index → ℕ)
    (y : (p : e.Slots n) → Fin (d p.1)) (p : e.Slots n) :
    (e.arrange w d y (grouping w p)).val = (y p).val := by
  rw [arrange,Equiv.piCongr_apply_apply]
  rfl

/-- Canonical coefficient of the child. The roles of the last two
coordinates are exchanged precisely for the exceptional child. -/
def childCoeff (i : e.Index) (x : Fin e.a) (y z : ℕ) : R :=
  match i with
  | some _ => if x.val+y=z then 1 else 0
  | none => if x.val+z=y then 1 else 0

theorem flip_raw (i : e.Index) (x : Fin e.a) (y z : ℕ) :
    e.raw R i (e.flip i x) y z = e.childCoeff R i x y z := by
  cases i with
  | some _ => rfl
  | none => simp [flip,raw,childCoeff]

def children (x : e.Xs n) (y : e.Inputs n) (z : e.Outputs n) : R :=
  ∏ i : e.Index, ∏ j : Fin (n i),
    e.childCoeff R i (x ⟨i,j⟩) (y ⟨i,j⟩).val (z ⟨i,j⟩).val

theorem grouped (w : Word m n) (x : e.Xs n) (y : e.Inputs n) (z : e.Outputs n) :
    e.product R w.val w.val (e.arrangeX w x)
      (e.arrange w e.inDim y) (e.arrange w e.outDim z) = e.children R x y z := by
  unfold product children
  rw [← Equiv.prod_comp (grouping w),Fintype.prod_sigma]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [arrange_val,arrange_val,arrangeX,Equiv.piCongr_apply_apply,grouping_symbol]
  exact e.flip_raw R i _ _ _

end SparseCounting.Wide.Window.Step
