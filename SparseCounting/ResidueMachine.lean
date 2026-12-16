import SparseCounting.Collected
import SparseCounting.Stored

/-!
# A bounded-cost compiler for modular additions

Each cell of a register is a collected polynomial. A join emits one term
per pair of input terms and groups the results by residue and support.
The work charge allows a linear scan per insertion. It includes empty
cells, reading the arguments and allocating the new register.
-/

noncomputable section
open Finset
namespace SparseCounting.Expansion

variable {n q : ℕ} {K : Type} [Field K]
abbrev Register (n q : ℕ) (K : Type) [Field K] := Fin q → Poly n K

def mass (P : Register n q K) := ∑ i, (P i).support.card

def delta (K : Type) [Field K] (q : ℕ) (v : ℕ) (t : Fin q) : K :=
  if v % q = t.val then 1 else 0

def Represents (P : Register n q K) (v : Bits n → ℕ) :=
  ∀ z i, eval z (P i) = delta K q (v z) i

def load (i : Option (Fin n)) (t : Fin q) : Poly n K :=
  Finsupp.single ∅ (delta K q 0 t) +
    match i with
    | none => 0
    | some j => Finsupp.single {j} (delta K q 1 t - delta K q 0 t)

theorem load_spec (i : Option (Fin n)) :
    Represents (load i : Register n q K) (wire i) := by
  intro z t
  cases i with
  | none => simp [load, monomial, wire]
  | some j =>
    cases h : z j <;> simp [load, monomial, bit, h, wire]

def merge (f : ℕ → ℕ) (P Q : Register n q K) (t : Fin q) : Poly n K :=
  ∑ i, ∑ j, if (i.val + f j.val) % q = t.val then times (P i) (Q j) else 0

def Compatible (q : ℕ) (f : ℕ → ℕ) := ∀ x, f (x % q) % q = f x % q

theorem merge_spec {P Q : Register n q K} {u v : Bits n → ℕ} {f : ℕ → ℕ}
    (hq : 0 < q) (hf : Compatible q f) (hP : Represents P u) (hQ : Represents Q v) :
    Represents (merge f P Q) (fun z ↦ u z + f (v z)) := by
  intro z t
  let a : Fin q := ⟨u z % q, Nat.mod_lt _ hq⟩
  let b : Fin q := ⟨v z % q, Nat.mod_lt _ hq⟩
  unfold merge
  rw [map_sum, sum_eq_single a]
  · rw [map_sum, sum_eq_single b]
    · have h : (a.val + f b.val) % q = (u z + f (v z)) % q := by
        simp only [a, b, Nat.mod_add_mod]
        rw [Nat.add_mod (u z) (f (v z % q)), hf, ← Nat.add_mod]
      simp [h, apply_ite (eval z), hP z, hQ z, delta, a, b, Nat.add_mod]
    · intro j _ hj
      have he : v z % q ≠ j.val := fun e ↦ hj (Fin.ext e.symm)
      split <;> simp [hQ z, delta, he]
    · simp
  · intro i _ hi
    have he : u z % q ≠ i.val := fun e ↦ hi (Fin.ext e.symm)
    rw [map_sum]
    exact sum_eq_zero fun j _ ↦ by split <;> simp [hP z, delta, he]
  · simp

/-- Loop over all pairs of cells and their keys. The extra positions
include the row and column headers, even for an empty cell. -/
def visits (P Q : Register n q K) : ℕ :=
  ∑ i, ∑ j, ((P i).support.card + 1) * ((Q j).support.card + 1)

/-- Allow a linear dictionary scan for each insertion, before cancellation.
A separate pass for every target residue is affordable. -/
def mergeWork (P Q : Register n q K) := (q+1) * (visits P Q + 1)^2

theorem visits_eq (P Q : Register n q K) :
    visits P Q = (q + mass P) * (q + mass Q) := by
  unfold visits mass
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_add_distrib, sum_add_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  ring

def joinCost (q a b : ℕ) := (q + 1) * ((q + a + 1) * (q + b + 1)) ^ 2

theorem merge_work_le {a b : ℕ} {P Q : Register n q K}
    (hP : mass P ≤ a) (hQ : mass Q ≤ b) : mergeWork P Q ≤ joinCost q a b := by
  rw [mergeWork, visits_eq, joinCost]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h := Nat.mul_le_mul (Nat.add_le_add_left hP q) (Nat.add_le_add_left hQ q)
  rw [Nat.add_mul _ 1, Nat.mul_add (q+a) _ 1, Nat.mul_one, Nat.one_mul]
  omega

inductive Tree (n : ℕ) where
  | input (i : Option (Fin n))
  | join (f : ℕ → ℕ) (left right : Tree n)

namespace Tree

def val : Tree n → Bits n → ℕ
  | input i => wire i
  | join f L R => fun z ↦ L.val z + f (R.val z)

def nodes : Tree n → ℕ
  | input _ => 1
  | join _ L R => L.nodes + R.nodes + 1

/-- The operands are compiled once per occurrence. The first component
of the result is the entire histogram, the second is its work. -/
def run (q : ℕ) (K : Type) [Field K] : Tree n → Register n q K × ℕ
  | input i => (load i, q+1)
  | join f L R =>
    let a := L.run q K
    let b := R.run q K
    (merge f a.1 b.1, a.2 + b.2 + mergeWork a.1 b.1)

def Fits (K : Type) [Field K] (q s : ℕ) (v : Bits n → ℕ) :=
  ∀ t : Fin q, Sparse (fun z ↦ delta K q (v z) t) n s

/-- A width certificate covers every partial sum. -/
def Safe (K : Type) [Field K] (q s : ℕ) : Tree n → Prop
  | input i => Fits K q s (wire i)
  | join f L R => Compatible q f ∧ L.Safe K q s ∧ R.Safe K q s ∧
      Fits K q s (join f L R).val

theorem run_spec {s : ℕ} (hq : 0 < q) (t : Tree n) (h : t.Safe K q s) :
    Represents (t.run q K).1 t.val ∧ mass (t.run q K).1 ≤ q * s ∧
    (t.run q K).2 ≤ t.nodes * joinCost q (q*s) (q*s) := by
  have bound (a : Tree n) (ha : Fits K q s a.val)
      (hr : Represents (a.run q K).1 a.val) : mass (a.run q K).1 ≤ q*s := by
    have hb (i : Fin q) := (collected ((a.run q K).1 i)
      ((ha i).congr fun z ↦ (hr z i).symm)).1
    exact (sum_le_sum (s := univ) (fun i _ ↦ hb i)).trans_eq (by simp)
  induction t with
  | input i =>
    refine ⟨load_spec i, bound _ h (load_spec i), ?_⟩
    simp only [run, nodes, one_mul, joinCost]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  | join f L R il ir =>
    obtain ⟨hf,hl,hr,ht⟩ := h
    obtain ⟨a,ha,ha'⟩ := il hl
    obtain ⟨b,hb,hb'⟩ := ir hr
    have he := merge_spec hq hf a b
    refine ⟨he, bound _ ht he, ?_⟩
    simp only [run, nodes, Nat.add_mul, one_mul]
    exact Nat.add_le_add (Nat.add_le_add ha' hb') (merge_work_le ha hb)

end Tree
end SparseCounting.Expansion
