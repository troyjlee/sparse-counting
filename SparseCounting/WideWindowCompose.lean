import SparseCounting.WideWindowAt
import SparseCounting.WideWindowRules

/-!
# Composition over the full tree

Each hypothesis is imposed at a node of the given tree with that
node's actual reach. Descending into a subtree multiplies the incoming
reach by the branch probability. The ordinary branches are all counted
separately in the tensor, the scale and the overhead.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window.Tree

variable {A : Type*} {R : Type*} [CommMonoid A] [CommMonoid R]
variable (L : Rules A R) (P : Shape → ℚ → A) (D H : Step → ℚ → A)
variable (g : Step → ℚ → R) (c : Step → ℚ → ℕ)

def Local (e : Step) (r : ℚ) :=
  L.Rel (P e.parent r * D e r)
    ((∏ i : e.Index, P (e.child i) (r * e.prob i)) * H e r)
    (g e r) (c e r)

variable {s : Shape} (t : Tree s)

theorem composeAt (r : ℚ) (h : t.internals.everyAt r (Local L P D H g c)) :
    L.Rel (P s r * t.internals.prodAt r D)
      (t.leaves.prodAt r P * t.internals.prodAt r H)
      (t.internals.prodAt r g) (t.internals.sumAt r c) := by
  induction t generalizing r with
  | leafX | leafY | leafZ =>
    rw [internals,leaves,Family.prod_emptyAt,Family.prod_emptyAt,Family.prod_emptyAt,
      Family.sum_emptyAt,Family.prod_singletonAt]
    exact L.refl _
  | fork e x y hx hy =>
    rw [internals] at h
    obtain ⟨h₁,hh⟩ := Family.every_prependAt h
    have h₂ (i : e.Index) :
        L.Rel (P (e.child i) (r*e.prob i) *
          (e.select x.internals y.internals i).prodAt (r*e.prob i) D)
          ((e.select x.leaves y.leaves i).prodAt (r*e.prob i) P *
            (e.select x.internals y.internals i).prodAt (r*e.prob i) H)
          ((e.select x.internals y.internals i).prodAt (r*e.prob i) g)
          ((e.select x.internals y.internals i).sumAt (r*e.prob i) c) := by
      cases i with
      | none => exact hy _ (Family.every_mergeAt hh none)
      | some j => exact hx _ (Family.every_mergeAt hh (some j))
    have hp := L.prod h₂
    rw [prod_mul_distrib,prod_mul_distrib] at hp
    simp only [internals,leaves,Family.prod_prependAt,Family.sum_prependAt,
      Family.prod_mergeAt,Family.sum_mergeAt]
    exact L.join h₁ hp

/-- Products range over actual nodes and leaves, without any quotient
by multiplicity or symmetry of the children. -/
theorem compose (h : ∀ v : t.Node, L.Rel
    (P (t.step v).parent (t.reach v) * D (t.step v) (t.reach v))
    ((∏ i : (t.step v).Index,
      P ((t.step v).child i) (t.edgeReach ⟨v,i⟩)) * H (t.step v) (t.reach v))
    (g (t.step v) (t.reach v)) (c (t.step v) (t.reach v))) :
    L.Rel (P s 1 * ∏ v : t.Node, D (t.step v) (t.reach v))
      ((∏ l : t.Leaf, P (t.leafShape l) (t.leafReach l)) *
        ∏ v : t.Node, H (t.step v) (t.reach v))
      (∏ v : t.Node, g (t.step v) (t.reach v))
      (∑ v : t.Node, c (t.step v) (t.reach v)) := by
  have hh : t.internals.everyAt 1 (Local L P D H g c) := by
    intro j
    rw [one_mul]
    exact h j
  have hs := composeAt L P D H g c t 1 hh
  simp only [Family.prodAt,Family.sumAt,one_mul] at hs
  exact hs

end SparseCounting.Wide.Window.Tree
