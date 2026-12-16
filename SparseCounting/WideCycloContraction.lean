import SparseCounting.WideCycloNode

/-!
# Contraction of the three executable node maps

The parent monomials choose a shared digit vector, a copy and an input
index in each window position. Their sum at a fixed pair of parameter
choices is exactly the packed coefficient of the two grid identities.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window.Step
open TypeCount Cyclo

variable (e : Step) (A : Type*) [CommRing A] {m q κ B T : ℕ} {n : e.Index → ℕ}

def parentOutput (x : Fin m → Fin e.a) (w : Fin m → Fin e.c × Fin (e.b+1)) :
    Fin m → Fin e.c × Fin (e.a+(e.b+1)-1) :=
  fun p ↦ ((w p).1, ⟨(x p).val + (w p).2.val, by omega⟩)

private theorem word_dot (hq : 0 < q) (t : ℕ) (i j : Fin m → e.Index)
    (x : Fin m → Fin e.a) (y : e.Ys i) (z : e.Zs j) :
    ∑ w : Fin m → Fin e.c × Fin (e.b+1),
      (∏ p, e.inWeight (zeta A q^t) (i p) (y p) (w p).1 (w p).2) *
      (∏ p, e.outWeight (↑(node A hq t)⁻¹ : Ext A q) (j p) (z p)
        (e.parentOutput x w p).1 (e.parentOutput x w p).2) =
      e.evaluated A hq t i j x y z := by
  let f (p : Fin m) (a : Fin e.c × Fin (e.b+1)) :=
    e.inWeight (zeta A q^t) (i p) (y p) a.1 a.2 *
      e.outWeight (↑(node A hq t)⁻¹ : Ext A q) (j p) (z p) a.1
        ⟨(x p).val + a.2.val, by omega⟩
  trans ∑ w : Fin m → Fin e.c × Fin (e.b+1), ∏ p, f p (w p)
  · refine sum_congr rfl fun w _ ↦ ?_
    rw [← prod_mul_distrib]
    rfl
  rw [← Fintype.prod_sum f, evaluated]
  exact prod_congr rfl fun p _ ↦ Fintype.sum_prod_type (f p)

theorem leg_contract (hq : 0 < q) (label : Word m n ↪ (Fin κ → Fin B))
    (i l r : Word m n) (j k : Fin κ → Fin T)
    (x : e.Xs n) (y : e.Inputs n) (z : e.Outputs n) (s : Copies q κ B T) :
    ∑ a : Fin m → Fin e.a, ∑ w : Fin m → Fin e.c × Fin (e.b+1),
      e.sharedLeg A label (s,a) (i,x) * e.inLeg A label (s,w) ((l,y),j) *
        e.outLeg A hq label (s,e.parentOutput a w) ((r,z),k) =
      e.packedAtom A hq label i l r j k x y z s := by
  rw [sum_eq_single_of_mem (e.arrangeX i x) (mem_univ _)]
  · unfold packedAtom Step.atom
    erw [← e.word_dot A hq s.2.val l.val r.val (e.arrangeX i x)
      (e.arrange l e.inDim y) (e.arrange r e.outDim z), mul_sum]
    refine sum_congr rfl fun w _ ↦ ?_
    simp only [sharedLeg, inLeg, outLeg, ite_true, mul_one]
    ring
  · intro a _ ha
    exact sum_eq_zero fun w _ ↦ by simp [sharedLeg, ha]

theorem leg_sum (hm : m < q) (label : Word m n ↪ (Fin κ → Fin B))
    (hgrid : B+T-1 ≤ q) (hdeg : κ*(B-1)^2 < q)
    (i l r : Word m n) (j k : Fin κ → Fin T)
    (x : e.Xs n) (y : e.Inputs n) (z : e.Outputs n) :
    ∑ s : Copies q κ B T, ∑ a : Fin m → Fin e.a, ∑ w : Fin m → Fin e.c × Fin (e.b+1),
      e.sharedLeg A label (s,a) (i,x) * e.inLeg A label (s,w) ((l,y),j) *
        e.outLeg A (Nat.zero_lt_of_lt hm) label (s,e.parentOutput a w) ((r,z),k) =
      if i=l ∧ l=r ∧ j=k then (q : Ext A q)^(κ+2) * e.children (Ext A q) x y z else 0 := by
  simp_rw [e.leg_contract A]
  exact e.node_coefficient A label hm hgrid hdeg i l r j k x y z

end SparseCounting.Wide.Window.Step
