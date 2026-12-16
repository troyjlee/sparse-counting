import SparseCounting.WideSymmetry
import SparseCounting.WideWindowSelection

/-!
# Reduction of the universal circuit bound to the unsymmetrized tree

The remaining finite maps have source D_L times the product of the
three shared-axis factors and target D_H times the leaf product and
separator volumes. All costs are per source entry of the relevant leg.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window
namespace Tree
variable {s : Shape} (t : Tree s)

def share (M : ℕ) (l : Leg) := ∏ j : t.Node,
  if (t.step j).shared = l then (t.step j).c ^ t.m M j else 1

def edge (M u : ℕ) (l r : Leg) :=
  (∏ j : t.Leaf, ((t.leafShape j).dim l)^t.leafM M j) *
    ∏ j : t.Node, if (t.step j).shared = r then t.volume M u j else 1

theorem share_product (M : ℕ) : t.share M .Y * t.share M .X = t.E M := by
  rw [share,share,← prod_mul_distrib,E]
  refine prod_congr rfl (fun i _ ↦ ?_)
  cases (t.step i).shared <;> simp

theorem edge_product (M u : ℕ) :
    t.edge M u .X .Y * t.edge M u .Y .X = t.F M u := by
  rw [edge,edge,F,leafArea,mul_mul_mul_comm,← prod_mul_distrib,← prod_mul_distrib]
  congr 1
  · refine prod_congr rfl (fun i _ ↦ ?_)
    rw [← mul_pow]
    rcases t.leaf_cases i with h|h|h <;> rw [h] <;> rfl
  · refine prod_congr rfl (fun i _ ↦ ?_)
    cases (t.step i).shared <;> simp

/-- Equation (2) with three gate bounds, before pairing or rounding. -/
def MapsAt (M u q P n m : ℕ) :=
  Nonempty (Axis.Scheme (Cyclo.source q (inputs n m))
    (Fin (t.H M)) (Fin (t.L M u q))
    (t.share M .Y) (t.Ez M) (t.share M .X)
    (t.edge M u .X .Y) (t.W M u) (t.edge M u .Y .X)
    ((q : Cyclo.Ext (Free n m) q) ^ t.e1 M u) ((M+1)^P))

def Maps (u : ℕ) := ∃ P M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → t.Admissible M u →
  ∀ q : ℕ, Padding.InRange M u q → ∀ n m : ℕ, t.MapsAt M u q P n m

variable {t} {M u q P n m : ℕ}

theorem MapsAt.restrict (g : t.Admissible M u) (hq : Padding.InRange M u q)
    (h : t.MapsAt M u q P n m) : t.RestrictionAt M u q (P+1) n m := by
  obtain ⟨U⟩ := h
  have V := U.pairFin
  rw [t.share_product,t.edge_product,← pow_mul,Nat.mul_comm (t.e1 M u) 2] at V
  have hb : t.I M ≤ t.S M :=
    (Nat.le_self_pow (by decide : 8 ≠ 0) _).trans (t.I_pow_le_S M)
  have hl : 0 < t.L M u q :=
    Nat.mul_pos g.toValid.Q_pos (pow_pos (Nat.zero_lt_of_lt hq.1) _)
  let : NeZero (t.L M u q) := ⟨hl.ne'⟩
  have hk : t.L M u q ^ 2 ≤ t.H M * t.H M * t.rho M u q := by
    rw [← sq]; exact g.toValid.L_sq_le
  let e : (Fin (t.L M u q) × Fin (t.L M u q)) ↪
      (Fin (t.rho M u q) × Fin (t.H M * t.H M)) :=
    Short.place (by
      simp only [Fintype.card_prod,Fintype.card_fin]
      rw [mul_comm (t.rho M u q),← sq]; exact hk)
  let A := V.outside (t.E_dvd_S M) hb (t.E_lam_le M u) (t.I_mu_le M u)
  refine ⟨(A.copies e).weaken ?_⟩
  rw [Fintype.card_prod,Fintype.card_fin,← sq]
  have hp : (M+1)^P+(M+1)^P ≤ (M+1)^(P+1) := by
    rw [pow_succ,← mul_two]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (le_of_lt g.hM))
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)) hp).trans_eq ?_
  ring

theorem Maps.restrictions (h : t.Maps u) : t.Restrictions u := by
  obtain ⟨P,M₀,h⟩ := h
  exact ⟨P+1,M₀,fun M hM g q hq n m ↦ (h M hM g q hq n m).restrict g hq⟩

end Tree

theorem fast_of_maps {α : ℝ} (ha : α < 1/2)
    (h : ∀ (N : ℕ), 2 ≤ N → ∀ (t : Tree (.Z N N)) (u : ℕ), 2 ≤ u → t.Maps u) :
    Fast α := fast_of_restrictions ha fun N hN t u hu ↦ (h N hN t u hu).restrictions

end SparseCounting.Wide.Window
