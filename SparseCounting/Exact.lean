import SparseCounting.Layout
import SparseCounting.Stored

/-!
# Exact digit sparsity on the dyadic tree

A flat array can permute, repeat or omit variables and can include fixed zeros.
All estimates are uniform in the array, the slot and the requested place value.
-/

open Finset

namespace SparseCounting.Layout

variable {n p T k : ℕ} [hp : Fact p.Prime]

def value (A : Layout k) (u : Fin (2 ^ k) → Option (Fin n)) (j : A.plan.Slot)
    (z : Bits n) : ℕ :=
  A.plan.encode (A.feed (fun i ↦ wire (u i) z)) j

/-- A size bound and a cost bound are propagated together. The former ensures
that all quotient series in the high branch are finite with few factors. -/
def Valid (p T : ℕ) [Fact p.Prime] (A : Layout k) : Prop :=
  ∀ {n : ℕ} (u : Fin (2 ^ k) → Option (Fin n)) (j : A.plan.Slot),
    (∀ z, A.value u j z ≤ p ^ (3 * k)) ∧ HasDigits p (budget T k) (A.value u j)

theorem valid_leaf (hk : 2 ^ k ≤ T) : Valid p T (leaf k) := by
  intro n u j
  refine ⟨?_, leaf_digits hk u⟩
  intro z
  change (∑ i, wire (u i) z) ≤ _
  calc
    _ ≤ ∑ _i : Fin (2 ^ k), 1 := Finset.sum_le_sum fun _ _ ↦ wire_le _ _
    _ = 2 ^ k := by simp
    _ ≤ p ^ k := Nat.pow_le_pow_left hp.out.two_le _
    _ ≤ _ := Nat.pow_le_pow_right hp.out.pos (by omega)

theorem valid_split {A : Layout (half k)} (hk : 1 < k) (ha : Valid p T A) :
    Valid p T (split k (p ^ promotion p k) (Nat.pow_pos hp.out.pos) A) := by
  intro n u j
  let sub (i : Fin (blocks k)) (r : Fin (2 ^ half k)) := u (blockIndex k (i, r))
  have hc : Fintype.card (Fin (blocks k)) ≤ 2 ^ k := by
    rw [Fintype.card_fin]
    exact blocks_le k
  change Bool × A.plan.Slot at j
  obtain ⟨b, j⟩ := j
  let v (i : Fin (blocks k)) := A.value (sub i) j
  have hv (i) : HasDigits p (budget T (half k)) (v i) := (ha (sub i) j).2
  have hb (i z) : v i z ≤ p ^ (3 * half k) := (ha (sub i) j).1 z
  cases b with
  | false =>
    refine ⟨fun z ↦ high_bound k (fun i ↦ v i z) _ (fun i ↦ hb i z),
      high_digits v hv (half_lt hk) hc ?_⟩
    exact fun i z ↦ (hb i z).trans_lt (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self _))
  | true =>
    exact ⟨fun z ↦ low_bound k (fun i ↦ v i z), low_digits v hv (half_lt hk) hc⟩

theorem valid_dyadic (hT : 2 ≤ T) (k : ℕ) : Valid p T (dyadic p T k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [dyadic]
    by_cases h : 1 < k ∧ T < 2 ^ k
    · rw [dite_eq_left h]
      exact valid_split h.1 (ih (half k) (half_lt h.1))
    · rw [dite_eq_right h]
      apply valid_leaf
      by_cases hk : 1 < k
      · omega
      · have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 1)
        exact hl.trans hT

/-- Lemma 3 with explicit constants. At place w = p^a the very same expansion
has degree at most w and at most 2^((⌊log₂ T⌋ + 4098) * w) terms. -/
theorem exact_digit (hT : 2 ≤ T) (u : Fin (2 ^ k) → Option (Fin n))
    (j : (dyadic p T k).plan.Slot) (a : ℕ) :
    Sparse (fun z ↦ (digit p a ((dyadic p T k).value u j z) : ZMod p))
      (p ^ a) (2 ^ ((Nat.log 2 T + 4098) * p ^ a)) :=
  ((valid_dyadic hT k u j).2 a).mono le_rfl
    (Nat.pow_le_pow_right (by decide) (budget_le T k (p ^ a)))

/-- Decoding these entries recovers the count of the wired input. -/
theorem decode_values (T : ℕ) (u : Fin (2 ^ k) → Option (Fin n)) (z : Bits n) :
    (dyadic p T k).plan.decode (fun j ↦ (dyadic p T k).value u j z) =
      ∑ i, wire (u i) z :=
  dyadic_decode T k (fun i ↦ wire (u i) z)

end SparseCounting.Layout
