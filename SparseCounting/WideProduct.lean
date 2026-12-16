import SparseCounting.WideFamily

/-!
# Product rules for tensor coordinates
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Net

def Rename.piIndex {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (f : J → Net) :
    Rename (pi f) (pi (fun i ↦ f (e i))) where
  x := (Equiv.piCongrLeft (fun j ↦ (f j).X) e).symm
  y := (Equiv.piCongrLeft (fun j ↦ (f j).Y) e).symm
  z := (Equiv.piCongrLeft (fun j ↦ (f j).Z) e).symm
  i := (Equiv.piCongrLeft (fun j ↦ (f j).I) e).symm
  hx _ := rfl
  hy _ := rfl
  hz _ := rfl

def Rename.piOption {I : Type} [Fintype I] (f : Option I → Net) :
    Rename (pi f) ((f none).prod (pi (fun i ↦ f (some i)))) where
  x := Equiv.piOptionEquivProd
  y := Equiv.piOptionEquivProd
  z := Equiv.piOptionEquivProd
  i := Equiv.piOptionEquivProd
  hx _ := rfl
  hy _ := rfl
  hz _ := rfl

theorem kind_pi {I : Type} [Fintype I] (f : I → Net) :
    (pi f).kind = ∏ i, (f i).kind := by
  classical
  refine Fintype.induction_empty_option (P := fun J ↦
      ∀ f : J → Net, (pi f).kind = ∏ i, (f i).kind)
    (fun A D h e ih ↦ ?_) ?_ (fun A h ih ↦ ?_) I f
  · let := Fintype.ofEquiv _ e.symm
    intro k
    rw [(Rename.piIndex e k).eq,ih]
    exact Equiv.prod_comp e (fun i ↦ (k i).kind)
  · intro k
    rw [Fintype.prod_empty,← kind_scalar]
    exact Rename.eq ⟨Equiv.ofUnique _ _,Equiv.ofUnique _ _,Equiv.ofUnique _ _,
      Equiv.ofUnique _ _,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩
  · intro k
    rw [(Rename.piOption k).eq,kind_prod,ih,Fintype.prod_option]

theorem kind_pow (T : Net) (m : ℕ) :
    (pi (fun _ : Fin m ↦ T)).kind = T.kind ^ m := by simp [kind_pi]

theorem kind_diag {I : Type} [Fintype I] : (diag I).kind = (D (Fintype.card I)).kind :=
  Rename.eq ⟨Fintype.equivFin _,Fintype.equivFin _,Fintype.equivFin _,Fintype.equivFin _,
    fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩

theorem D_mul (a b : ℕ) : (D (a*b)).kind = (D a).kind * (D b).kind :=
  Eq.symm (Rename.eq (T := (D a).prod (D b))
    ⟨finProdFinEquiv,finProdFinEquiv,finProdFinEquiv,finProdFinEquiv,
      fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩)

theorem D_one : (D 1).kind = 1 := by
  simpa using (kind_diag (I := Unit)).symm.trans kind_scalar

def diagHom : ℕ →* Kind where
  toFun n := (D n).kind
  map_one' := D_one
  map_mul' := D_mul

theorem D_prod {I : Type} [Fintype I] (f : I → ℕ) :
    (D (∏ i, f i)).kind = ∏ i, (D (f i)).kind := map_prod diagHom f _

end SparseCounting.Wide.Net
