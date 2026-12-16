import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Exact accounting for promoted remainders

All arithmetic in this module is in the natural numbers. In particular decoding never
requires inversion of the promotion factor in the coefficient field.
-/

namespace SparseCounting

variable {ι : Type*} [Fintype ι]

/-- Sum of the multiples of the promotion factor. -/
def high (M : ℕ) (v : ι → ℕ) : ℕ := M * ∑ i, v i / M

/-- Remainders are stored at place M. -/
def low (M : ℕ) (v : ι → ℕ) : ℕ := M * ∑ i, v i % M

theorem split_decode {M : ℕ} (hM : 0 < M) (v : ι → ℕ) :
    high M v + low M v / M = ∑ i, v i := by
  unfold high low
  rw [Nat.mul_div_cancel_left _ hM, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Nat.div_add_mod (v i) M

/-- The residue readout only needs the high sum modulo the requested modulus. -/
theorem split_decode_mod {M : ℕ} (hM : 0 < M) (q : ℕ) (v : ι → ℕ) :
    (high M v % q + low M v / M) % q = (∑ i, v i) % q := by
  rw [Nat.mod_add_mod, split_decode hM]

/-- A symmetric tree specifies the arity and promotion factor separately at each level.
Leaves receive integer counts. -/
inductive Plan where
  | leaf
  | node (arity M : ℕ) (positive : 0 < M) (child : Plan)

namespace Plan

def Input : Plan → Type
  | .leaf => ℕ
  | .node k _ _ t => Fin k → t.Input

def Slot : Plan → Type
  | .leaf => Unit
  | .node _ _ _ t => Bool × t.Slot

def total : (t : Plan) → t.Input → ℕ
  | .leaf, x => x
  | .node _ _ _ t, x => ∑ i, t.total (x i)

/-- False keeps the high part, true stores the promoted remainder. -/
def encode : (t : Plan) → t.Input → t.Slot → ℕ
  | .leaf, x, _ => x
  | .node _ M _ t, x, (false, j) => high M (fun i ↦ t.encode (x i) j)
  | .node _ M _ t, x, (true, j) => low M (fun i ↦ t.encode (x i) j)

def merge (M : ℕ) {α : Type} (v : Bool × α → ℕ) (j : α) : ℕ :=
  v (false, j) + v (true, j) / M

def decode : (t : Plan) → (t.Slot → ℕ) → ℕ
  | .leaf, v => v ()
  | .node _ M _ t, v => t.decode (merge M v)

/-- Sum the encoded leaf counts slot by slot, even if there are no trees in the batch.
No rounding assumption on an arbitrary decoded vector is needed. -/
theorem decode_sum (t : Plan) (x : ι → t.Input) :
    t.decode (fun j ↦ ∑ i, t.encode (x i) j) = ∑ i, t.total (x i) := by
  induction t generalizing ι with
  | leaf => rfl
  | node k M hM t ih =>
    let y : ι × Fin k → t.Input := fun a ↦ x a.1 a.2
    have hs (j : t.Slot) :
        merge M (fun z ↦ ∑ i, (node k M hM t).encode (x i) z) j =
          ∑ a, t.encode (y a) j := by
      simp only [merge, encode, high, low, ← Finset.mul_sum, Nat.mul_div_cancel_left _ hM]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      simpa only [high, low, Nat.mul_div_cancel_left _ hM, y] using
        split_decode hM (fun r ↦ t.encode (x i r) j)
    change t.decode (merge M (fun z ↦ ∑ i, (node k M hM t).encode (x i) z)) = _
    rw [funext hs, ih y, Fintype.sum_prod_type]
    rfl

/-- Lossless decoding at arbitrary depth. -/
theorem decode_encode (t : Plan) (x : t.Input) : t.decode (t.encode x) = t.total x := by
  simpa using t.decode_sum (fun _ : Unit ↦ x)

/-- Reduce only the distinguished slot, obtained by always following the high branch. -/
def reduceMain : (t : Plan) → ℕ → (t.Slot → ℕ) → t.Slot → ℕ
  | .leaf, q, v, j => v j % q
  | .node _ _ _ t, q, v, (false, j) => t.reduceMain q (fun a ↦ v (false, a)) j
  | .node _ _ _ _, _, v, (true, j) => v (true, j)

/-- The decoding path from the distinguished slot contains no division. -/
theorem decode_add (t : Plan) (q : ℕ) (v u : t.Slot → ℕ) :
    t.decode (fun j ↦ t.reduceMain q v j + u j) % q =
    t.decode (fun j ↦ v j + u j) % q := by
  induction t with
  | leaf => exact Nat.mod_add_mod _ _ _
  | node k M hM t ih =>
    simp only [decode]
    unfold merge
    simp only [reduceMain, Nat.add_assoc]
    exact ih (fun j ↦ v (false, j))
      (fun j ↦ u (false, j) + (v (true, j) + u (true, j)) / M)

theorem decode_residue (t : Plan) (q : ℕ) (x : t.Input) :
    t.decode (t.reduceMain q (t.encode x)) % q = t.total x % q := by
  simpa [decode_encode] using t.decode_add q (t.encode x) (fun _ ↦ 0)

end Plan
end SparseCounting
