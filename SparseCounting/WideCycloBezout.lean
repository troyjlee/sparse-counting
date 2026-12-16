import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Two orders and an integral recovery formula

For a size bound N, the chosen order is a positive power of a given prime
and is at most pN for N positive. Two independently scaled results can be
combined over every commutative ring with the same integer coefficients.
-/

noncomputable section
namespace SparseCounting.Wide.Cyclo

/-- Smallest positive power of p strictly above N for p ≥ 2. -/
def order (p N : ℕ) : ℕ := p ^ (Nat.log p N + 1)

theorem order_gt {p : ℕ} (hp : 1 < p) (N : ℕ) : N < order p N :=
  Nat.lt_pow_succ_log_self hp N

theorem order_le_mul (p : ℕ) {N : ℕ} (hN : 0 < N) : order p N ≤ p * N := by
  rw [order, pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hN.ne')

theorem order_le_pow {p j N : ℕ} (hN : 0 < N) (hj : N < p ^ j) :
    order p N ≤ p ^ j := by
  have hp : 0 < p := by
    by_contra! h
    have : p = 0 := by omega
    subst p
    cases j <;> simp at hj; omega
  exact Nat.pow_le_pow_right hp (Nat.log_lt_of_lt_pow hN.ne' hj)

theorem orders_coprime (a b e f : ℕ) :
    Nat.Coprime ((2 ^ a) ^ e) ((3 ^ b) ^ f) :=
  ((((show Nat.Coprime 2 3 by decide).pow_left a).pow_right b).pow_left e).pow_right f

/-- Small representatives of a Bézout pair. The bounds control the bit
lengths of constants without assumptions on the base ring. -/
theorem bezout_bounded {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (h : Nat.Coprime u v) :
    ∃ a b : ℤ, a.natAbs < v ∧ b.natAbs ≤ u ∧ a * (u : ℤ) + b * (v : ℤ) = 1 := by
  obtain ⟨x, y, hxy⟩ := h.isCoprime
  have hu' : 0 < (u : ℤ) := by omega
  have hv' : 0 < (v : ℤ) := by omega
  let a := x % v
  let b := y + (x / v) * u
  have hab : a * u + b * v = 1 := by
    dsimp [a, b]
    rw [Int.emod_def, ← hxy]
    ring
  have ha : 0 ≤ a := Int.emod_nonneg x hv'.ne'
  have ha' : a < v := Int.emod_lt_of_pos x hv'
  have hb : -(u : ℤ) ≤ b := by
    apply (mul_le_mul_iff_left₀ hv').mp
    have hlt := mul_lt_mul_of_pos_right ha' hu'
    rw [neg_mul, mul_comm (u : ℤ)]
    omega
  have hb' : b ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hv').mp
    rw [one_mul]
    have hpos := mul_nonneg ha hu'.le
    omega
  exact ⟨a, b, by omega, by omega, hab⟩

theorem orders_bezout (N e f : ℕ) :
    ∃ a b : ℤ, a.natAbs < (order 3 N) ^ f ∧ b.natAbs ≤ (order 2 N) ^ e ∧
      a * ((order 2 N : ℤ) ^ e) + b * ((order 3 N : ℤ) ^ f) = 1 := by
  have h2 : 0 < order 2 N := (Nat.zero_le N).trans_lt (order_gt (by decide) N)
  have h3 : 0 < order 3 N := (Nat.zero_le N).trans_lt (order_gt (by decide) N)
  simpa only [Nat.cast_pow] using bezout_bounded (pow_pos h2 e) (pow_pos h3 f)
    (orders_coprime (Nat.log 2 N + 1) (Nat.log 3 N + 1) e f)

/-- The coefficients work simultaneously in all rings, with no condition
on either scale being regular or invertible. -/
theorem combine {u v : ℕ} {a b : ℤ} (h : a * (u : ℤ) + b * (v : ℤ) = 1)
    {R : Type*} [CommRing R] (x : R) :
    (a : R) * ((u : R) * x) + (b : R) * ((v : R) * x) = x := by
  have h' : (a : R) * (u : R) + (b : R) * (v : R) = 1 := by
    simpa using congrArg (Int.castRingHom R) h
  rw [← mul_assoc, ← mul_assoc, ← add_mul, h', one_mul]

theorem recover {N e f : ℕ} {a b : ℤ}
    (h : a * ((order 2 N : ℤ) ^ e) + b * ((order 3 N : ℤ) ^ f) = 1)
    {R : Type*} [CommRing R] (x : R) :
    (a : R) * ((order 2 N : R)^e * x) + (b : R) * ((order 3 N : R)^f * x) = x := by
  simpa only [Nat.cast_pow] using
    combine (u := (order 2 N)^e) (v := (order 3 N)^f) (a := a) (b := b) (by
      simpa only [Nat.cast_pow] using h) x

end SparseCounting.Wide.Cyclo
