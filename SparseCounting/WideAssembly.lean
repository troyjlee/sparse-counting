import SparseCounting.WideFactors
import SparseCounting.WideCycloRoot
import SparseCounting.WideCycloNodeCost

/-!
# Transform cost of the assembled tree

The root is charged once per repeat and every internal node once.
Since the tree is fixed, all costs per source entry are bounded by
a single polynomial in the repetition parameter.
-/

noncomputable section
namespace SparseCounting.Wide.Window.Tree
open Cyclo

def mapDegree (u : ℕ) := 2+(2*u+4)*8

theorem overhead_bound {M u q r : ℕ} (hr : r ≤ M) (hq : Padding.InRange M u q) :
    (M+r)*q^8 ≤ (M+1)^mapDegree u := by
  rw [mapDegree,pow_add,pow_mul]
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_left hq.2 8)
  rw [sq,add_mul,mul_add,one_mul,mul_one]
  omega

variable {N M u q : ℕ} {t : Tree (.Z N N)}

theorem maps_of_nodes (hN : 2 ≤ N) (hM : max (2*N) (Fintype.card t.Node) ≤ M)
    (hq : Padding.InRange M u q) (n m : ℕ)
    (step : ∀ v, t.AtNode M u q (zeta (Free n m) q) v) :
    t.MapsAt M u q (mapDegree u) n m := by
  have hr := (le_max_right _ _).trans hM
  have hn : 2*N ≤ M := (le_max_left _ _).trans hM
  have hm : M < q := (Nat.le_self_pow (by omega) M).trans_lt hq.1
  have ht := Net.root (Free n m) hN (by omega : 2*N-1 ≤ q)
  rw [two_mul] at ht
  have hs := assemble t _ ht step
  have hw : zeta (Free n m) q ∈ Cyclo.source q (inputs n m) := .inr ⟨1,pow_one _⟩
  exact Net.scheme_of_rel hw (Net.rel_weaken hs (overhead_bound hr hq))

end SparseCounting.Wide.Window.Tree
