import SparseCounting.WideWindowSupport
import SparseCounting.WideCycloNet

/-!
# The source of a node as a tensor product in physical order
-/

noncomputable section
namespace SparseCounting.Wide.Window.Step
open Net

variable (e : Step) (q κ B T m : ℕ)

def splitWord (m a b : ℕ) : (Fin m → Fin a × Fin b) ≃
    (Fin m → Fin b) × (Fin m → Fin a) where
  toFun w := (fun j => (w j).2,fun j => (w j).1)
  invFun p := fun j => (p.2 j,p.1 j)
  left_inv _ := rfl
  right_inv _ := rfl

theorem source_simple : (e.nodeSource q κ B T m).Simple := by
  rintro ⟨s,x,y⟩ ⟨t,v,w⟩ hx hy _
  exact Prod.ext (Prod.mk.inj hx).1 (Prod.ext (Prod.mk.inj hx).2 (Prod.mk.inj hy).2)

theorem source_support (x : e.SharedRow q κ B T m) (y : e.InRow q κ B T m)
    (z : e.OutRow q κ B T m) :
    (e.nodeSource q κ B T m).Supports x y z ↔
      (x.1=y.1 ∧ y.1=z.1) ∧
      (∀ j : Fin m, (x.2 j).val + (y.2 j).2.val = (z.2 j).2.val) ∧
      (fun j => (y.2 j).1) = (fun j => (z.2 j).1) := by
  constructor
  · rintro ⟨⟨s,v,w⟩,rfl,rfl,rfl⟩
    exact ⟨⟨rfl,rfl⟩,fun _ => rfl,rfl⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨(x.1,x.2,y.2),rfl,Prod.ext h₁ rfl,Prod.ext (h₁.trans h₂)
      (funext fun j => Prod.ext (congrFun h₄ j) (Fin.ext (h₃ j)))⟩

def sourceRename : Rename (e.nodeSource q κ B T m)
    ((diag (Copies q κ B T)).prod
      ((pi (fun _ : Fin m => conv e.a (e.b+1))).prod (spare (Fin m → Fin e.c)))) := by
  refine Rename.of_support (e.source_simple q κ B T m)
    ((simple_diag _).prod ((simple_pi (fun _ => points_simple _)).prod (simple_spare _)))
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit _).symm)
    (Equiv.prodCongr (Equiv.refl _) (splitWord m e.c (e.b+1)))
    (Equiv.prodCongr (Equiv.refl _) (splitWord m e.c (e.a+(e.b+1)-1))) ?_
  intro x y z
  rw [source_support,supports_prod,supports_prod,supports_diag,supports_spare,supports_pi]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    forall_congr' fun j => by rw [points_support]; rfl

theorem source_kind :
    (orient e.o (e.nodeSource q κ B T m)).kind =
      (Net.poly e.parent).kind ^ m *
        ((D (q^2 * (B+T-1)^κ)).kind * (Net.B e.shared (e.c^m)).kind) := by
  rw [((e.sourceRename q κ B T m).orient e.o).eq,orient_prod,orient_prod,
    orient_diag,orient_pi,kind_prod,kind_prod,kind_diag,copies_card,kind_pow,
    orient_conv,orient_spare,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact mul_left_comm _ _ _

end SparseCounting.Wide.Window.Step
