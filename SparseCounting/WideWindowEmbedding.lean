import SparseCounting.WideWindowGrouping

/-!
# Embedding exact-type sectors in full words

An unshared axis consists of its sector label together with one
coordinate from each slot. It embeds in the full word alphabet
without any padding at a single coordinate.
-/

noncomputable section
namespace SparseCounting.Wide.Window.Step
open TypeCount

variable (e : Step) (m : ℕ) (n : e.Index → ℕ)

def embed (d : e.Index → ℕ) :
    Word m n × ((p : e.Slots n) → Fin (d p.1)) ↪ (Fin m → Σ i : e.Index, Fin (d i)) where
  toFun P j := ⟨P.1.val j,e.arrange P.1 d P.2 j⟩
  inj' := by
    rintro ⟨w,y⟩ ⟨w',y'⟩ h
    have hw : w = w' := Subtype.ext (funext fun j => congrArg Sigma.fst (congrFun h j))
    subst w'
    have hy : y = y' := (e.arrange w d).injective
      (funext fun j => eq_of_heq (Sigma.mk.inj (congrFun h j)).2)
    exact Prod.ext rfl hy

def inEmbedding :
    Word m n × e.Inputs n ↪ (Fin m → Σ i : e.Index, Fin (e.inDim i)) :=
  e.embed m n e.inDim

def outEmbedding :
    Word m n × e.Outputs n ↪ (Fin m → Σ i : e.Index, Fin (e.outDim i)) :=
  e.embed m n e.outDim

theorem inAlphabet :
    Fintype.card (Σ i : e.Index, Fin (e.inDim i)) = e.c*(e.b+1) := by
  rw [Fintype.card_sigma]
  refine (Finset.sum_congr rfl fun i _ => Fintype.card_fin (e.inDim i)).trans ?_
  rw [inDim,sum_select,smul_eq_mul]
  exact (dimensions e.a e.b e.v e.ha).1

theorem outAlphabet :
    Fintype.card (Σ i : e.Index, Fin (e.outDim i)) = e.c*(e.a+(e.b+1)-1) := by
  rw [Fintype.card_sigma]
  refine (Finset.sum_congr rfl fun i _ => Fintype.card_fin (e.outDim i)).trans ?_
  rw [outDim,sum_select,smul_eq_mul]
  have ha := e.ha
  rw [show e.a+(e.b+1)-1 = e.a+e.b-1+1 by omega]
  exact (dimensions e.a e.b e.v e.ha).2

end SparseCounting.Wide.Window.Step
