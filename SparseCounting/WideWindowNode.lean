import SparseCounting.WideWindowGrouping

/-!
# The complete coefficient identity of one internal node

The three coordinate maps below take arbitrary exact-type word labels.
The result is diagonal in these labels and in the inner copy index.
Its common coefficient is independent of the word.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window.Step
open TypeCount Cyclo

variable (e : Step) (R : Type*) [CommRing R]
variable {m q κ B T : ℕ} {n : e.Index → ℕ}

def packedAtom (hq : 0 < q) (label : Word m n ↪ (Fin κ → Fin B))
    (i l r : Word m n) (j k : Fin κ → Fin T)
    (x : e.Xs n) (y : e.Inputs n) (z : e.Outputs n) (s : Copies q κ B T) : Ext R q :=
  e.atom R hq label (e.words m n) i l r j k
    (e.arrangeX i x) (e.arrange l e.inDim y) (e.arrange r e.outDim z) s

/-- A q²-grid sum simultaneously extracts the zero power, separates
the labels and isolates the inner copies. -/
theorem node_coefficient (label : Word m n ↪ (Fin κ → Fin B))
    (hm : m < q) (hq : B+T-1 ≤ q) (hdeg : κ*(B-1)^2 < q)
    (i l r : Word m n) (j k : Fin κ → Fin T)
    (x : e.Xs n) (y : e.Inputs n) (z : e.Outputs n) :
    (∑ s : Copies q κ B T, e.packedAtom R (Nat.zero_lt_of_lt hm)
      label i l r j k x y z s) =
    if i=l ∧ l=r ∧ j=k then (q : Ext R q)^(κ+2) * e.children (Ext R q) x y z else 0 := by
  refine (e.isolate R label (e.words m n) hm hq hdeg i l r j k
    (e.arrangeX i x) (e.arrange l e.inDim y) (e.arrange r e.outDim z)).trans ?_
  by_cases h : i=l ∧ l=r ∧ j=k
  · rw [ite_eq_left h,ite_eq_left h]
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact congrArg ((q : Ext R q)^(κ+2) * ·) (e.grouped (Ext R q) i x y z)
  · rw [ite_eq_right h,ite_eq_right h]

/-- Canonical minimal box, including the case of a single label. -/
def digitLabel (hB : 1 < B) (m : ℕ) (n : e.Index → ℕ) : Word m n ↪
    (Fin (Nat.clog B (Fintype.card (Word m n))) → Fin B) :=
  (Fintype.equivFin _).toEmbedding.trans (Cyclo.labels _ hB)

end SparseCounting.Wide.Window.Step
