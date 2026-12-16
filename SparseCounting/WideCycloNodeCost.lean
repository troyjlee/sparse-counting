import SparseCounting.WideCycloNodeMap
import SparseCounting.WideTypeParams

/-!
# A common polynomial overhead at each node

The factor q⁸ is independent of the tree. Every dimension of the local
window is bounded by the arity, which in turn is bounded by the digit base.
-/

noncomputable section
namespace SparseCounting.Wide.Window
open Cyclo

theorem Step.nodeFactor_le (e : Step) {q κ r m : ℕ} (hq : 3 ≤ q)
    (hk : κ ≤ q) (hr : r ≤ q) (hm : m ≤ q) (hc : e.c ≤ q) :
    e.nodeFactor q κ r m ≤ q^8 := by
  have hv := e.hv
  have hd : e.a + e.b + 1 ≤ 2*q + 1 := by unfold Step.c copies at hc; omega
  have hL := Nat.mul_le_mul hc hd
  have hw : q+4*e.c+6+2 ≤ q+4*q+6+2 := by omega
  have h₁ := Nat.mul_le_mul hk (Nat.mul_le_mul_right (coeffCost q + 2) hr)
  have h₂ := Nat.mul_le_mul hm (Nat.mul_le_mul hL hw)
  unfold nodeFactor rowFactor legFactor
  refine (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right h₁ q) 2) 1) h₂).trans ?_
  calc
    _ = 16*q^4 + 25*q^3 + 12*q^2 + q + 3 := by unfold coeffCost; ring
    _ ≤ 57*q^4 := by
      have h₁ := Nat.pow_le_pow_right (show 0 < q by omega) (show 3 ≤ 4 by decide)
      have h₂ := Nat.pow_le_pow_right (show 0 < q by omega) (show 2 ≤ 4 by decide)
      have h₃ := Nat.le_self_pow (by decide : 4 ≠ 0) q
      omega
    _ ≤ q^8 := by
      rw [show 8 = 4 + 4 by decide, pow_add]
      exact Nat.mul_le_mul_right _ ((by decide : 57 ≤ 3^4).trans (Nat.pow_le_pow_left hq _))

namespace Tree.Valid

variable {s : Shape} {t : Tree s} {M u q : ℕ}

/-- The exact finite restriction available at every internal node of a
fixed admissible tree, with no free choice of any of the child dimensions. -/
def nodeMap (g : t.Valid M u) (A : Type*) [CommRing A]
    (hq : M^(2*u+2) < q) (v : t.Node) :
    Net.Map (zeta A q)
      ((t.step v).nodeSource q (t.digits M u v) (Digits.B M u) (M^t.axis u v) (t.m M v))
      ((t.step v).nodeTarget (t.digits M u v) (M^t.axis u v) (t.m M v) (t.childM M v))
      ((q : Ext A q)^(t.digits M u v + 2)) (q^8) := by
  have hM : M < q := (Nat.le_self_pow (by omega) M).trans_lt hq
  have hB := Digits.base_gt g.hM g.hu
  have hT := pow_pos (Nat.zero_lt_one.trans g.hM) (t.axis u v)
  have hm := (m_le g.hd v).trans_lt hM
  have hr := (g.grid_length v).trans hq.le
  have hd := (g.grid_degree v).trans_lt hq
  have hb : Digits.B M u ≤ q := by omega
  have hc : (t.step v).c ≤ q := (Nat.le_add_right _ 2).trans
    ((t.arity_le v).trans (g.ha.trans hb))
  have h₃ : 3 ≤ q := by have := g.hM; omega
  exact ((t.step v).nodeMap A hm ((t.step v).digitLabel hB _ (t.childM M v))
    hr hd (Nat.zero_lt_one.trans hB) hT).weaken
      ((t.step v).nodeFactor_le h₃ ((g.digits_le v).trans hM.le) hr hm.le hc)

end Tree.Valid
end SparseCounting.Wide.Window
