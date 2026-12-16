import SparseCounting.Split
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.Ring

/-!
# Coefficient extraction after splitting a count

The digit at index k has place value p^k. The two factorizations use only powers
of X at least p^m, even for the low part.
-/

open Polynomial Finset

namespace SparseCounting

def digit (p k v : ℕ) : ℕ := v / p ^ k % p

/-- The low digits, with a place value for each contribution. -/
theorem digit_sum (p r v : ℕ) :
    ∑ j ∈ range r, p ^ j * digit p j v = v % p ^ r := by
  have h (s : ℕ) :
      (∑ j ∈ range s, p ^ j * digit p j v) + p ^ s * (v / p ^ s) = v := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [sum_range_succ, Nat.add_assoc, pow_succ, ← Nat.div_div_eq_div_mul,
        Nat.mul_assoc (p ^ s), ← Nat.mul_add]
      unfold digit
      rw [Nat.mod_add_div]
      exact ih
  exact Nat.add_right_cancel ((h r).trans (Nat.mod_add_div v (p ^ r)).symm)

variable {p : ℕ} [hp : Fact p.Prime]

/-- The prime-power case of Lucas's theorem. -/
theorem choose_digit (k v : ℕ) : v.choose (p ^ k) % p = digit p k v := by
  induction k generalizing v with
  | zero => simp [digit]
  | succ k ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := v) (k := p * p ^ k) (p := p)
    change v.choose (p * p ^ k) % p = _ % p at h
    rw [pow_succ', h, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.out.pos,
      Nat.choose_zero_right, one_mul, ih]
    simp only [digit, Nat.div_div_eq_div_mul, pow_succ']

/-- A digit as one coefficient of the ordinary binomial generating polynomial. -/
theorem coeff_digit (k v : ℕ) :
    ((1 + X : (ZMod p)[X]) ^ v).coeff (p ^ k) = (digit p k v : ZMod p) := by
  rw [coeff_one_add_X_pow, ← choose_digit, ZMod.natCast_mod]

noncomputable def promoted (p m r v : ℕ) : (ZMod p)[X] :=
  ∏ j ∈ range r, (1 + X ^ (p ^ (m + j))) ^ digit p j v

theorem promoted_eq (m r v : ℕ) :
    promoted p m r v = (1 + X : (ZMod p)[X]) ^ (p ^ m * (v % p ^ r)) := by
  unfold promoted
  rw [← digit_sum, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Nat.mul_assoc, ← pow_add, pow_mul, add_pow_char_pow _ _ p, one_pow]

variable {ι : Type*} [Fintype ι]

/-- Low remainders promoted by M = p^m. -/
theorem low_coeff (k m : ℕ) (v : ι → ℕ) :
    (∏ i, promoted p m m (v i)).coeff (p ^ k) =
      (digit p k (low (p ^ m) v) : ZMod p) := by
  simp_rw [promoted_eq]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, coeff_digit]
  rfl

/-- Restore each quotient to its original place. The bound says that r digits
suffice for each quotient, with no condition on the size of their sum. -/
theorem high_coeff (k m r : ℕ) (v : ι → ℕ) (h : ∀ i, v i / p ^ m < p ^ r) :
    (∏ i, promoted p m r (v i / p ^ m)).coeff (p ^ k) =
      (digit p k (high (p ^ m) v) : ZMod p) := by
  have e (i : ι) : promoted p m r (v i / p ^ m) =
      (1 + X : (ZMod p)[X]) ^ (p ^ m * (v i / p ^ m)) := by
    rw [promoted_eq, Nat.mod_eq_of_lt (h i)]
  simp_rw [e]
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, coeff_digit]
  rfl

/-- Selecting orders ℓ in the factors at positions e cannot spend more than w
on their original places d. At most w / M factors can be selected with multiplicity. -/
theorem selection_bounds (d e ℓ : ι → ℕ) (M w : ℕ) (hM : 0 < M)
    (hd : ∀ i, d i ≤ e i) (he : ∀ i, M ≤ e i) (hw : ∑ i, e i * ℓ i = w) :
    (∑ i, d i * ℓ i) ≤ w ∧ (∑ i, ℓ i) ≤ w / M := by
  constructor
  · rw [← hw]
    exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (hd i)
  · rw [Nat.le_div_iff_mul_le hM, Nat.mul_comm, Finset.mul_sum, ← hw]
    exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (he i)

end SparseCounting
