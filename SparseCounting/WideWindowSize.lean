import SparseCounting.WideWindowConstruction

/-!
# Size of the expanded tree

The count includes every copy of an ordinary subtree, as required
for the global products and gate estimates.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window

namespace Family
variable {X : Type}

theorem card_prepend (a : X) (x : Family X) :
    Fintype.card (prepend a x).Index = Fintype.card x.Index + 1 :=
  Fintype.card_option

theorem card_merge (e : Step) (x y : Family X) :
    Fintype.card (merge e x y).Index =
      ∑ i : e.Index, Fintype.card (e.select x y i).Index := by
  change Fintype.card (Σ i : e.Index, (e.select x y i).Index) = _
  rw [Fintype.card_sigma]

end Family

namespace Tree
variable {s : Shape}

def vertices (t : Tree s) := Fintype.card t.Node + Fintype.card t.Leaf

theorem fork_vertices {e : Step} (x : Tree e.ordinary) (y : Tree e.switched) :
    (fork e x y).vertices = 1 + ∑ i : e.Index, e.select x.vertices y.vertices i := by
  unfold vertices Node Leaf
  rw [internals,leaves,Family.card_prepend,Family.card_merge,Family.card_merge,
    add_comm _ 1,add_assoc,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by cases i <;> rfl

theorem limits.vertices_le {t : Tree s} {d a : ℕ} (h : t.limits d a) :
    t.vertices ≤ (a+1)^d := by
  induction t generalizing d with
  | leafX | leafY | leafZ =>
    change 1 ≤ (a+1)^d
    exact Nat.one_le_pow d _ (Nat.succ_pos _)
  | fork e x y hx hy =>
    obtain ⟨h₁,h₂⟩ := h
    rw [depth] at h₁
    rw [arity] at h₂
    cases d with
    | zero => omega
    | succ d =>
      have h₃ := hx (d := d) ⟨by omega,by omega⟩
      have h₄ := hy (d := d) ⟨by omega,by omega⟩
      have hb (i : e.Index) : e.select x.vertices y.vertices i ≤ (a+1)^d := by
        cases i with
        | none => exact h₄
        | some _ => exact h₃
      rw [fork_vertices,pow_succ',add_mul,one_mul,add_comm 1]
      have hs := sum_le_sum (s := univ) fun i _ => hb i
      rw [sum_const,card_univ,e.arity,smul_eq_mul] at hs
      exact Nat.add_le_add (hs.trans (Nat.mul_le_mul_right _ (show e.c+2 ≤ a by omega)))
        (Nat.one_le_pow d _ (Nat.succ_pos _))

end Tree
end SparseCounting.Wide.Window
