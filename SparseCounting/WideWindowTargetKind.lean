import SparseCounting.WideWindowSupport
import SparseCounting.WideCycloNet

/-!
# The target of a node as a tensor product in physical order
-/

noncomputable section
namespace SparseCounting.Wide.Window.Step
open Net TypeCount

variable (e : Step)

abbrev childNet (i : e.Index) :=
  points (fun (x : Fin e.a) (y : Fin (e.inDim i)) (z : Fin (e.outDim i)) =>
    e.childMatch i x y.val z.val)

def flipRename : Rename (e.childNet none) (conv e.a e.v).swapYZ := by
  refine Rename.of_support (points_simple _) (points_simple _).swapYZ
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) ?_
  intro x y z
  erw [supports_swapYZ,points_support,points_support]
  rfl

theorem child_kind (i : e.Index) :
    (orient e.o (e.childNet i)).kind = (Net.poly (e.child i)).kind := by
  cases i with
  | none =>
    rw [(e.flipRename.orient e.o).eq,orient_swap]
    exact orient_conv _ _ _
  | some _ => exact orient_conv e.o e.a e.b

variable (κ T m : ℕ) (n : e.Index → ℕ)

def targetRename : Rename (e.nodeTarget κ T m n)
    ((diag (Word m n)).prod
      ((pi (fun p : e.Slots n => e.childNet p.1)).prod (spare (Fin κ → Fin T)))) := by
  refine Rename.of_support (points_simple e.nodeMatch)
    ((simple_diag _).prod ((simple_pi (fun _ => points_simple _)).prod (simple_spare _)))
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit _).symm)
    (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) ?_
  intro x y z
  rw [points_support,supports_prod,supports_prod,supports_diag,supports_spare,supports_pi]
  simp only [nodeMatch,childNet,points_support,Sigma.forall,Equiv.prodCongr_apply,
    Equiv.prodAssoc_apply]
  tauto

theorem target_kind :
    (orient e.o (e.nodeTarget κ T m n)).kind =
      (∏ i : e.Index, (Net.poly (e.child i)).kind^n i) *
        ((D (Fintype.card (Word m n))).kind * (Net.B e.shared (T^κ)).kind) := by
  rw [((e.targetRename κ T m n).orient e.o).eq,orient_prod,orient_prod,
    orient_diag,orient_pi,kind_prod,kind_prod,kind_diag,kind_pi,
    orient_spare,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  simp_rw [child_kind]
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_left_comm _ _ _

end SparseCounting.Wide.Window.Step
