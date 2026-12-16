import SparseCounting.WideContract

/-!
# Coordinate renamings and the commutative monoid of finite tensors
-/

noncomputable section
namespace SparseCounting.Wide.Net
variable {T U V W : Net}

structure Rename (T U : Net) where
  x : T.X ≃ U.X
  y : T.Y ≃ U.Y
  z : T.Z ≃ U.Z
  i : T.I ≃ U.I
  hx : ∀ a, U.x (i a) = x (T.x a)
  hy : ∀ a, U.y (i a) = y (T.y a)
  hz : ∀ a, U.z (i a) = z (T.z a)

namespace Rename

def refl (T : Net) : Rename T T :=
  ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _,Equiv.refl _,
    fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩

def symm (f : Rename T U) : Rename U T where
  x := f.x.symm
  y := f.y.symm
  z := f.z.symm
  i := f.i.symm
  hx a := by rw [Equiv.eq_symm_apply,← f.hx,Equiv.apply_symm_apply]
  hy a := by rw [Equiv.eq_symm_apply,← f.hy,Equiv.apply_symm_apply]
  hz a := by rw [Equiv.eq_symm_apply,← f.hz,Equiv.apply_symm_apply]

def trans (f : Rename T U) (g : Rename U V) : Rename T V where
  x := f.x.trans g.x
  y := f.y.trans g.y
  z := f.z.trans g.z
  i := f.i.trans g.i
  hx a := by simp only [Equiv.trans_apply,g.hx,f.hx]
  hy a := by simp only [Equiv.trans_apply,g.hy,f.hy]
  hz a := by simp only [Equiv.trans_apply,g.hz,f.hz]

def both (f : Rename T U) (g : Rename V W) : Rename (T.prod V) (U.prod W) where
  x := Equiv.prodCongr f.x g.x
  y := Equiv.prodCongr f.y g.y
  z := Equiv.prodCongr f.z g.z
  i := Equiv.prodCongr f.i g.i
  hx _ := Prod.ext (f.hx _) (g.hx _)
  hy _ := Prod.ext (f.hy _) (g.hy _)
  hz _ := Prod.ext (f.hz _) (g.hz _)

def assoc (T U V : Net) : Rename ((T.prod U).prod V) (T.prod (U.prod V)) :=
  ⟨Equiv.prodAssoc _ _ _,Equiv.prodAssoc _ _ _,Equiv.prodAssoc _ _ _,
    Equiv.prodAssoc _ _ _,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩

def swap (T U : Net) : Rename (T.prod U) (U.prod T) :=
  ⟨Equiv.prodComm _ _,Equiv.prodComm _ _,Equiv.prodComm _ _,
    Equiv.prodComm _ _,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩

end Rename

abbrev diag (I : Type) [Fintype I] : Net :=
  ⟨I,I,I,I,inferInstance,inferInstance,inferInstance,inferInstance,id,id,id⟩

abbrev scalar := diag Unit

def Rename.right (T : Net) : Rename (T.prod scalar) T :=
  ⟨Equiv.prodPUnit _,Equiv.prodPUnit _,Equiv.prodPUnit _,
    Equiv.prodPUnit _,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩

def relabel : Setoid Net where
  r T U := Nonempty (Rename T U)
  iseqv := ⟨fun T ↦ ⟨.refl T⟩,fun ⟨f⟩ ↦ ⟨f.symm⟩,fun ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩⟩

def Kind := Quotient relabel

def kind (T : Net) : Kind := Quotient.mk relabel T

theorem Rename.eq (f : Rename T U) : T.kind = U.kind :=
  Quotient.sound (s := relabel) (a := T) (b := U) ⟨f⟩

def times : Kind → Kind → Kind :=
  Quotient.lift₂ (s₁ := relabel) (s₂ := relabel) (fun T U ↦ (T.prod U).kind)
    (by rintro T U V W ⟨f⟩ ⟨g⟩; exact (f.both g).eq)

instance : CommMonoid Kind where
  one := scalar.kind
  mul := times
  one_mul := by
    intro x
    exact Quotient.inductionOn (s := relabel) x (fun T ↦
      ((Rename.swap scalar T).trans (Rename.right T)).eq)
  mul_one := by
    intro x
    exact Quotient.inductionOn (s := relabel) x (fun T ↦ (Rename.right T).eq)
  mul_comm := by
    intro x y
    exact Quotient.inductionOn₂ (s₁ := relabel) (s₂ := relabel) x y
      (fun T U ↦ (Rename.swap T U).eq)
  mul_assoc := by
    intro x y z
    induction x using Quotient.inductionOn with
    | _ T =>
      induction y using Quotient.inductionOn with
      | _ U =>
        induction z using Quotient.inductionOn with
        | _ V => exact (Rename.assoc T U V).eq

theorem kind_prod (T U : Net) : (T.prod U).kind = T.kind * U.kind := rfl
theorem kind_scalar : scalar.kind = 1 := rfl

end SparseCounting.Wide.Net
