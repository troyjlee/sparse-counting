import SparseCounting.WideWindowProbability
import Mathlib.Data.Fintype.Sigma

/-!
# Typed trees of polynomial products

Each fork stores the two kinds of subtrees. Its finite set of
children contains a separate copy of the ordinary subtree at each
ordinary index. The index types of nodes and leaves retain all copies.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window

/-- A weighted finite family with rational positive weights. -/
structure Family (A : Type) where
  Index : Type
  finite : Fintype Index
  value : Index → A
  weight : Index → ℚ
  pos : ∀ i, 0 < weight i

attribute [instance] Family.finite

namespace Family

variable {A : Type}

def empty (A : Type) : Family A where
  Index := Empty
  finite := inferInstance
  value := Empty.elim
  weight := Empty.elim
  pos := fun i => Empty.elim i

def singleton (a : A) : Family A where
  Index := Unit
  finite := inferInstance
  value := fun _ => a
  weight := fun _ => 1
  pos := fun _ => zero_lt_one

def prepend (a : A) (x : Family A) : Family A where
  Index := Option x.Index
  finite := inferInstance
  value := fun i => Option.elim i a x.value
  weight := fun i => Option.elim i 1 x.weight
  pos i := by cases i with
              | none => exact zero_lt_one
              | some j => exact x.pos j

def merge (e : Step) (x y : Family A) : Family A where
  Index := Σ i : e.Index, (e.select x y i).Index
  finite := inferInstance
  value := fun j => (e.select x y j.1).value j.2
  weight := fun j => e.prob j.1 * (e.select x y j.1).weight j.2
  pos j := mul_pos (e.prob_pos j.1) ((e.select x y j.1).pos j.2)

def total (x : Family A) (f : A → ℝ) :=
  ∑ j : x.Index, (x.weight j:ℝ) * f (x.value j)

theorem total_empty (f : A → ℝ) : (empty A).total f = 0 := by
  change ∑ j : Empty, ((j.elim:ℚ):ℝ) * f j.elim = 0
  simp

theorem total_singleton (a : A) (f : A → ℝ) : (singleton a).total f = f a := by
  change ∑ _ : Unit, ((1:ℚ):ℝ) * f a = _
  simp

theorem total_prepend (a : A) (x : Family A) (f : A → ℝ) :
    (prepend a x).total f = f a + x.total f := by
  change ∑ j : Option x.Index, ((j.elim 1 x.weight:ℚ):ℝ) * f (j.elim a x.value) = _
  simp [Fintype.sum_option,total]

theorem total_merge (e : Step) (x y : Family A) (f : A → ℝ) :
    (merge e x y).total f =
      ∑ i : e.Index, (e.prob i:ℝ) * e.select (x.total f) (y.total f) i := by
  change ∑ j : (Σ i : e.Index, (e.select x y i).Index),
    ((e.prob j.1 * (e.select x y j.1).weight j.2 : ℚ) : ℝ) *
      f ((e.select x y j.1).value j.2) = _
  simp only [Fintype.sum_sigma,Rat.cast_mul,mul_assoc,← mul_sum]
  refine sum_congr rfl fun i _ => ?_
  cases i <;> rfl

end Family

inductive Tree : Shape → Type where
  | leafX : Tree (.X 1 2)
  | leafY : Tree (.Y 1 2)
  | leafZ : Tree (.Z 1 1)
  | fork (e : Step) (ordinary : Tree e.ordinary) (switched : Tree e.switched) : Tree e.parent

namespace Tree

variable {s : Shape}

def score : {s : Shape} → Tree s → ℝ
  | _, .leafX | _, .leafY | _, .leafZ => 0
  | _, .fork e x y => e.nextScore x.score y.score

def depth : {s : Shape} → Tree s → ℕ
  | _, .leafX | _, .leafY | _, .leafZ => 0
  | _, .fork _ x y => max x.depth y.depth + 1

def arity : {s : Shape} → Tree s → ℕ
  | _, .leafX | _, .leafY | _, .leafZ => 0
  | _, .fork e x y => max (e.c+2) (max x.arity y.arity)

def internals : {s : Shape} → Tree s → Family Step
  | _, .leafX | _, .leafY | _, .leafZ => Family.empty Step
  | _, .fork e x y => Family.prepend e (Family.merge e x.internals y.internals)

def leaves : {s : Shape} → Tree s → Family Shape
  | _, .leafX => Family.singleton (.X 1 2)
  | _, .leafY => Family.singleton (.Y 1 2)
  | _, .leafZ => Family.singleton (.Z 1 1)
  | _, .fork e x y => Family.merge e x.leaves y.leaves

variable (t : Tree s)

abbrev Node := t.internals.Index
abbrev Leaf := t.leaves.Index
abbrev step : t.Node → Step := t.internals.value
abbrev reach : t.Node → ℚ := t.internals.weight
abbrev leafShape : t.Leaf → Shape := t.leaves.value
abbrev leafReach : t.Leaf → ℚ := t.leaves.weight
abbrev Edge := Σ j : t.Node, (t.step j).Index
def edgeReach (i : t.Edge) := t.reach i.1 * (t.step i.1).prob i.2

theorem reach_pos (j : t.Node) : 0 < t.reach j := t.internals.pos j
theorem leafReach_pos (j : t.Leaf) : 0 < t.leafReach j := t.leaves.pos j
theorem edgeReach_pos (j : t.Edge) : 0 < t.edgeReach j :=
  mul_pos (t.reach_pos j.1) ((t.step j.1).prob_pos j.2)

/-- The recursive score equals the sum of charges over all internal nodes. -/
theorem score_eq : t.score = ∑ j : t.Node, (t.reach j:ℝ) * (t.step j).charge := by
  change t.score = t.internals.total Step.charge
  induction t with
  | leafX | leafY | leafZ => simp [score,internals,Family.total_empty]
  | fork e x y hx hy =>
    rw [score,internals,Family.total_prepend,Family.total_merge,hx,hy,Step.nextScore,add_comm]

end Tree
end SparseCounting.Wide.Window
