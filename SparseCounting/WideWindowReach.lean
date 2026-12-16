import SparseCounting.WideWindowTree

/-!
# Reach probabilities and cancellation of intermediate factors
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window

theorem Step.prob_le_one (e : Step) (i : e.Index) : e.prob i ≤ 1 := by
  rw [← e.prob_sum]
  exact single_le_sum (fun j _ => (e.prob_pos j).le) (mem_univ i)

namespace Family

variable {A : Type} {x y : Family A} {P : A → Prop}

def bounded (u : Family A) := ∀ j, u.weight j ≤ 1
def all (u : Family A) (P : A → Prop) := ∀ j, P (u.value j)

theorem bounded_empty : (empty A).bounded := by
  intro i
  exact Empty.elim i

theorem bounded_singleton (a : A) : (singleton a).bounded := fun _ => le_rfl

theorem bounded_prepend (a : A) (hx : x.bounded) : (prepend a x).bounded := by
  intro i
  change Option x.Index at i
  cases i with
  | none => exact le_rfl
  | some j => exact hx j

theorem bounded_merge (e : Step) (hx : x.bounded) (hy : y.bounded) :
    (merge e x y).bounded := by
  intro j
  change Σ i : e.Index, (e.select x y i).Index at j
  obtain ⟨i,j⟩ := j
  have hi : (e.select x y i).bounded := by
    cases i with
    | none => exact hy
    | some _ => exact hx
  exact (mul_le_of_le_one_left ((e.select x y i).pos j).le (e.prob_le_one i)).trans (hi j)

theorem all_empty : (empty A).all P := by
  intro i
  exact Empty.elim i

theorem all_singleton {a : A} (ha : P a) : (singleton a).all P := fun _ => ha

theorem all_prepend {a : A} (ha : P a) (hx : x.all P) : (prepend a x).all P := by
  intro i
  change Option x.Index at i
  cases i with
  | none => exact ha
  | some j => exact hx j

theorem all_merge (e : Step) (hx : x.all P) (hy : y.all P) : (merge e x y).all P := by
  intro j
  change Σ i : e.Index, (e.select x y i).Index at j
  obtain ⟨i,j⟩ := j
  have hi : (e.select x y i).all P := by
    cases i with
    | none => exact hy
    | some _ => exact hx
  exact hi j

end Family

namespace Tree

variable {s : Shape} (t : Tree s)

theorem reach_le_one : ∀ j : t.Node, t.reach j ≤ 1 := by
  change t.internals.bounded
  induction t with
  | leafX | leafY | leafZ => exact Family.bounded_empty
  | fork e x y hx hy => exact Family.bounded_prepend e (Family.bounded_merge e hx hy)

theorem leafReach_le_one : ∀ j : t.Leaf, t.leafReach j ≤ 1 := by
  change t.leaves.bounded
  induction t with
  | leafX | leafY | leafZ => exact Family.bounded_singleton _
  | fork e x y hx hy => exact Family.bounded_merge e hx hy

theorem arity_le : ∀ j : t.Node, (t.step j).c+2 ≤ t.arity := by
  change t.internals.all (fun e => e.c+2 ≤ t.arity)
  induction t with
  | leafX | leafY | leafZ => exact Family.all_empty
  | fork e x y hx hy =>
    rw [internals,arity]
    refine Family.all_prepend (le_max_left _ _) (Family.all_merge e ?_ ?_)
    · exact fun j => (hx j).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact fun j => (hy j).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem leaf_cases : ∀ j : t.Leaf,
    t.leafShape j = .X 1 2 ∨ t.leafShape j = .Y 1 2 ∨ t.leafShape j = .Z 1 1 := by
  change t.leaves.all (fun s => s = .X 1 2 ∨ s = .Y 1 2 ∨ s = .Z 1 1)
  induction t with
  | leafX => exact Family.all_singleton (Or.inl rfl)
  | leafY => exact Family.all_singleton (Or.inr (Or.inl rfl))
  | leafZ => exact Family.all_singleton (Or.inr (Or.inr rfl))
  | fork e x y hx hy => exact Family.all_merge e hx hy

/-- Multiplicative ratios telescope after taking logarithms on physical legs.
The identity holds for any function of the shape. -/
theorem telescope (f : Shape → ℝ) :
    f s + ∑ j : t.Node, (t.reach j:ℝ) *
      ((∑ i : (t.step j).Index, ((t.step j).prob i:ℝ) * f ((t.step j).child i)) -
        f (t.step j).parent) =
      ∑ j : t.Leaf, (t.leafReach j:ℝ) * f (t.leafShape j) := by
  let delta (e : Step) := (∑ i : e.Index, (e.prob i:ℝ) * f (e.child i)) - f e.parent
  change f s + t.internals.total delta = t.leaves.total f
  induction t with
  | leafX | leafY | leafZ => simp [internals,leaves,Family.total_empty,Family.total_singleton]
  | fork e x y hx hy =>
    rw [internals,leaves,Family.total_prepend,Family.total_merge,Family.total_merge]
    change f e.parent + ((_ - f e.parent) + _) = _
    rw [← add_assoc,add_sub_cancel,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_add]
    cases i with
    | none => exact congrArg (fun a => (e.prob none:ℝ) * a) hy
    | some j => exact congrArg (fun a => (e.prob (some j):ℝ) * a) hx

end Tree
end SparseCounting.Wide.Window
