import SparseCounting.WideWindowNode
import SparseCounting.WideTypeSize

/-!
# The coefficient identity with the tree's actual parameters

The admissibility and order conditions used for parameter selection
supply every local hypothesis. The copy counts and degree exponents
are the ones entering the global factors L and e₁.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window.Tree
open Cyclo

variable {s : Shape} (t : Tree s)

abbrev Inner (M u : ℕ) (v : t.Node) := Fin (t.digits M u v) → Fin (M ^ t.axis u v)
abbrev Copies (M u q : ℕ) (v : t.Node) :=
  Step.Copies q (t.digits M u v) (Digits.B M u) (M ^ t.axis u v)

theorem inner_card (M u : ℕ) (v : t.Node) :
    Fintype.card (t.Inner M u v) = t.volume M u v := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  rfl

theorem copies_card (M u q : ℕ) (v : t.Node) :
    Fintype.card (t.Copies M u q v) = q^2 * t.grid M u v :=
  Step.copies_card _ _ _ _

theorem total_copies (M u q : ℕ) :
    (s.dim .Z)^M * ∏ v : t.Node, Fintype.card (t.Copies M u q v) = t.L M u q := by
  simp_rw [copies_card]
  rw [prod_mul_distrib,prod_const,card_univ,← pow_mul,L,Q]
  ring

theorem total_scale {A : Type*} [CommMonoid A] (M u : ℕ) (r : A) :
    r^M * ∏ v : t.Node, r^(t.digits M u v + 2) = r^(t.e1 M u) := by
  rw [prod_pow_eq_pow_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← pow_add,e1]
  congr 1
  omega

variable {t} {M u q : ℕ}

theorem Valid.node_sum (g : t.Valid M u) (hq : M^(2*u+2) < q) (R : Type*) [CommRing R]
    (v : t.Node) (i l r : t.Label M v) (j k : t.Inner M u v)
    (x : (t.step v).Xs (t.childM M v)) (y : (t.step v).Inputs (t.childM M v))
    (z : (t.step v).Outputs (t.childM M v)) :
    (∑ a : t.Copies M u q v, (t.step v).packedAtom R (Nat.zero_lt_of_lt hq)
      ((t.step v).digitLabel (Digits.base_gt g.hM g.hu) (t.m M v) (t.childM M v))
      i l r j k x y z a) =
    if i=l ∧ l=r ∧ j=k then (q : Ext R q)^(t.digits M u v+2) *
      (t.step v).children (Ext R q) x y z else 0 := by
  have hm : t.m M v < q := (m_le g.hd v).trans_lt
    ((Nat.le_self_pow (by omega) M).trans_lt hq)
  exact (t.step v).node_coefficient R
    ((t.step v).digitLabel (Digits.base_gt g.hM g.hu) (t.m M v) (t.childM M v)) hm
    ((g.grid_length v).trans hq.le) ((g.grid_degree v).trans_lt hq) i l r j k x y z

end SparseCounting.Wide.Window.Tree
