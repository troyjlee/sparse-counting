import SparseCounting.WideShapes
import SparseCounting.WideTree

/-!
# The outer products at the leaves
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Net
open Window

theorem mm_simple (a b c : ℕ) : (mm a b c).Simple := by
  rintro ⟨i,j,k⟩ ⟨u,v,w⟩ h₁ h₂ _
  exact Prod.ext (congrArg (fun p : Fin a × Fin b ↦ p.1) h₁) h₂

theorem mm_support {a c : ℕ} (x : Fin a × Fin 1) (y : Fin 1 × Fin c) (z : Fin a × Fin c) :
    (mm a 1 c).Supports x y z ↔ x.1 = z.1 ∧ y.2 = z.2 := by
  constructor
  · rintro ⟨⟨i,j,k⟩,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,k⟩
    exact ⟨(x.1,x.2,y.2),rfl,Prod.ext (Subsingleton.elim _ _) rfl,Prod.ext h k⟩

def leafX : Rename (poly (.X 1 2)) (mm 2 1 1) :=
  Rename.of_support (points_simple _) (mm_simple _ _ _)
    (Equiv.prodUnique (Fin 2) (Fin 1)).symm (Equiv.uniqueProd (Fin 1) (Fin 1)).symm
    (Equiv.prodUnique (Fin 2) (Fin 1)).symm (by
      intro x y z
      rw [points_support,mm_support]
      revert x y z
      change ∀ (x : Fin 2) (y : Fin 1) (z : Fin 2), y.val+z.val=x.val ↔ x=z ∧ y=default
      decide)

def leafY : Rename (poly (.Y 1 2)) (mm 1 1 2) :=
  Rename.of_support (points_simple _) (mm_simple _ _ _)
    (Equiv.prodUnique (Fin 1) (Fin 1)).symm (Equiv.uniqueProd (Fin 2) (Fin 1)).symm
    (Equiv.uniqueProd (Fin 2) (Fin 1)).symm (by
      intro x y z
      rw [points_support,mm_support]
      revert x y z
      change ∀ (x : Fin 1) (y z : Fin 2), x.val+z.val=y.val ↔ x=default ∧ y=z
      decide)

def leafZ : Rename (poly (.Z 1 1)) (mm 1 1 1) :=
  Rename.of_support (points_simple _) (mm_simple _ _ _)
    (Equiv.prodUnique (Fin 1) (Fin 1)).symm (Equiv.uniqueProd (Fin 1) (Fin 1)).symm
    (Equiv.uniqueProd (Fin 1) (Fin 1)).symm (by
      intro x y z
      rw [points_support,mm_support]
      revert x y z
      change ∀ (x y z : Fin 1), x.val+y.val=z.val ↔ x=default ∧ y=z
      decide)

variable {s : Shape} (t : Tree s)
theorem leaf_kind (i : t.Leaf) :
    (poly (t.leafShape i)).kind = (mm ((t.leafShape i).dim .X) 1
      ((t.leafShape i).dim .Y)).kind := by
  rcases t.leaf_cases i with h|h|h
  · rw [h]; exact leafX.eq
  · rw [h]; exact leafY.eq
  · rw [h]; exact leafZ.eq

theorem leaves (M : ℕ) :
    (∏ i : t.Leaf, (poly (t.leafShape i)).kind ^ t.leafM M i) =
    (mm (∏ i : t.Leaf, ((t.leafShape i).dim .X)^t.leafM M i) 1
      (∏ i : t.Leaf, ((t.leafShape i).dim .Y)^t.leafM M i)).kind := by
  simp_rw [leaf_kind,mm_pow,one_pow]
  rw [mm_all,prod_const_one]

end SparseCounting.Wide.Net
