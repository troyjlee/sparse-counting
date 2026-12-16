import SparseCounting.WideWindowPoly

/-!
# Oriented convolution and the unshared copy factor
-/

noncomputable section
namespace SparseCounting.Wide.Net
open Window

abbrev conv (a b : ℕ) :=
  points (fun (x : Fin a) (y : Fin b) (z : Fin (a+b-1)) => x.val+y.val=z.val)

/-- The missing leg is X in local coordinates. -/
abbrev spare (J : Type) [Fintype J] : Net :=
  ⟨Unit,J,J,J,inferInstance,inferInstance,inferInstance,inferInstance,
    fun _ => (),id,id⟩

theorem orient_conv (o : Orientation) (a b : ℕ) :
    (orient o (conv a b)).kind = (poly (o.shape a b)).kind := by
  have he : a+b-1 = b+a-1 := by omega
  cases o with
  | xyz => rfl
  | xzy =>
    refine Rename.eq (Rename.of_support (points_simple _).swapYZ (points_simple _)
      (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) ?_)
    intro x y z
    erw [supports_swapYZ,points_support,points_support]
    rfl
  | yxz =>
    refine Rename.eq (Rename.of_support (points_simple _).swapXY (points_simple _)
      (Equiv.refl _) (Equiv.refl _) (finCongr he) ?_)
    intro x y z
    erw [supports_swapXY,points_support,points_support]
    exact iff_of_eq (congrArg (· = z.val) (Nat.add_comm _ _))
  | yzx =>
    refine Rename.eq (Rename.of_support (points_simple _).swapYZ.swapXY (points_simple _)
      (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) ?_)
    intro x y z
    erw [supports_swapXY,supports_swapYZ,points_support,points_support]
    rfl
  | zxy =>
    refine Rename.eq (Rename.of_support (points_simple _).swapXY.swapYZ (points_simple _)
      (Equiv.refl _) (finCongr he) (Equiv.refl _) ?_)
    intro x y z
    erw [supports_swapYZ,supports_swapXY,points_support,points_support]
    exact iff_of_eq (congrArg (· = y.val) (Nat.add_comm _ _))
  | zyx =>
    refine Rename.eq (Rename.of_support (points_simple _).swapXY.swapYZ.swapXY (points_simple _)
      (finCongr he) (Equiv.refl _) (Equiv.refl _) ?_)
    intro x y z
    erw [supports_swapXY,supports_swapYZ,supports_swapXY,points_support,points_support]
    exact iff_of_eq (congrArg (· = x.val) (Nat.add_comm _ _))

variable (J : Type) [Fintype J]

private def pairOne : Unit ≃ Fin 1 × Fin 1 :=
  (Equiv.ofUnique Unit (Fin 1)).trans (Equiv.prodUnique _ _).symm

def spareX : Rename (spare J) (mm 1 1 (Fintype.card J)) :=
  let e := (Fintype.equivFin J).trans (Equiv.uniqueProd _ (Fin 1)).symm
  ⟨pairOne,e,e,e.trans (Equiv.uniqueProd _ (Fin 1)).symm,
    fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

def spareY : Rename (spare J).swapXY (mm (Fintype.card J) 1 1) :=
  let e := Fintype.equivFin J
  let f := e.trans (Equiv.prodUnique _ (Fin 1)).symm
  ⟨f,pairOne,f,e.trans ((Equiv.prodPUnit _).symm.trans (Equiv.prodCongr (Equiv.refl _) pairOne)),
    fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

def spareZ : Rename (spare J).swapXY.swapYZ (mm 1 (Fintype.card J) 1) :=
  let e := Fintype.equivFin J
  let f := e.trans (Equiv.prodUnique _ (Fin 1)).symm
  ⟨e.trans (Equiv.uniqueProd _ (Fin 1)).symm,f,pairOne,
    f.trans (Equiv.uniqueProd _ (Fin 1)).symm,
    fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem orient_spare (o : Orientation) :
    (orient o (spare J)).kind = (B o.shared (Fintype.card J)).kind := by
  cases o with
  | xyz | xzy => exact (spareX J).eq
  | yxz | yzx => exact (spareY J).eq
  | zxy | zyx => exact (spareZ J).eq

end SparseCounting.Wide.Net
