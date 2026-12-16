import SparseCounting.WideWindowCompose
import SparseCounting.WideTypeTree

/-!
# Tree composition in terms of integer multiplicities
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window.Tree

abbrev Factors (A : Type*) := (e : Step) → ℕ → (e.Index → ℕ) → A

def factorAt {A : Type*} (M : ℕ) (f : Factors A) (e : Step) (r : ℚ) :=
  f e (frequency M r) (fun i => frequency M (r*e.prob i))

variable {A : Type*} {R : Type*} [CommMonoid A] [CommMonoid R]
variable (L : Rules A R) (P : Shape → ℕ → A)
  (D H : Factors A) (g : Factors R) (c : Factors ℕ)
variable {s : Shape} (t : Tree s)

/-- The factors D and H may include both diagonal and shared-leg parts.
No uniformity over nodes outside the given tree is required. -/
theorem compose_counts (M : ℕ) (h : ∀ v : t.Node, L.Rel
    (P (t.step v).parent (t.m M v) * D (t.step v) (t.m M v) (t.childM M v))
    ((∏ i : (t.step v).Index, P ((t.step v).child i) (t.childM M v i)) *
      H (t.step v) (t.m M v) (t.childM M v))
    (g (t.step v) (t.m M v) (t.childM M v)) (c (t.step v) (t.m M v) (t.childM M v))) :
    L.Rel (P s M * ∏ v : t.Node, D (t.step v) (t.m M v) (t.childM M v))
      ((∏ l : t.Leaf, P (t.leafShape l) (t.leafM M l)) *
        ∏ v : t.Node, H (t.step v) (t.m M v) (t.childM M v))
      (∏ v : t.Node, g (t.step v) (t.m M v) (t.childM M v))
      (∑ v : t.Node, c (t.step v) (t.m M v) (t.childM M v)) := by
  have ht := compose L (fun s r => P s (frequency M r)) (factorAt M D) (factorAt M H)
    (factorAt M g) (factorAt M c) t h
  rw [show frequency M 1 = M by simp [frequency]] at ht
  exact ht

end SparseCounting.Wide.Window.Tree
