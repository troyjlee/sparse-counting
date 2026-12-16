import SparseCounting.Amplify
import SparseCounting.WalshShift

/-!
# The Fourier input and its Walsh consequence

This module takes Fourier rigidity as a hypothesis. WalshPrice.lean
derives it from rectangle geometry.
Only the specialization to powers of the two-element group is needed.
-/

noncomputable section
open Matrix
namespace SparseCounting

/-- The Walsh case of the estimate in the rank section. -/
def WalshRigidity (K : Type) [Field K] : Prop :=
  ∀ (r : ℕ) (b : ℝ) (R : ℕ), 16 ≤ b → b ≤ r →
    UniformRankLE (walsh K r) ((2 : ℝ)^(-b)) R →
    Real.sqrt (r*b) ≤ 7 * Real.logb 2 R

variable {K : Type} [Field K]

theorem WalshRigidity.bits (hw : WalshRigidity K) {r d : ℕ} {b : ℝ}
    (hb : 16 ≤ b) (hu : b ≤ r)
    (h : UniformRankLE (walsh K r) ((2 : ℝ)^(-b)) (2^d)) :
    Real.sqrt (r*b) ≤ 7 * d := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat, log_two_pow] using hw r b _ hb hu h

theorem boost_error {a b : ℝ} (hb : b ≤ a+16) :
    (2 : ℝ)^(-(16 : ℝ)) * 2^(-a) ≤ 2^(-b) := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- A common form of the logarithmic lower bounds before rounding the rank. -/
def BitLower (F : (n : ℕ) → Matrix (Bits n) (Bits n) K) : Prop :=
  ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) (a : ℝ) (d : ℕ), N ≤ n →
    Real.logb 2 3 ≤ a → a ≤ n → PRankLE (F n) ((2 : ℝ)^(-a)) (2^d) →
    Real.sqrt (n*a) ≤ C * (d+1)

theorem walsh_bit_lower (hw : WalshRigidity K) (h2 : (2 : K) ≠ 0) :
    BitLower (walsh K) := by
  obtain ⟨L,hL⟩ := amplification (show (0 : ℝ) < 2^(-(16 : ℝ)) by positivity)
  refine ⟨16,7*(2*L+1),by positivity,?_⟩
  intro n a d hn ha hu h
  let G := Matrix.of fun x y ↦ (-1/2 : K) * walsh K n x y + 1/2
  have hg : BinaryMatrix G := by
    intro x y
    simp only [G, walsh, of_apply]
    rcases neg_one_pow_eq_or K (overlap x y) with he | he <;> rw [he]
    · left
      ring
    · right
      field_simp
      ring
  have hp : PRankLE G ((2 : ℝ)^(-a)) (2^(d+1)) :=
    (h.affine (-1/2) (1/2)).mono le_rfl (extra_bit d)
  have hq := (hL hg (by positivity) ((error_third ha).trans (by norm_num)) hp).affine (-2) 1
  have hid : (Matrix.of fun x y ↦ -2 * G x y + 1) = walsh K n := by
    ext x y
    simp only [G, of_apply]
    field_simp
    ring
  rw [hid] at hq
  let b := max 16 a
  have hb : b ≤ a+16 := max_le (by linarith [log_three_bounds.1]) (by linarith)
  have hbn : b ≤ (n : ℝ) := max_le (by exact_mod_cast hn) hu
  have hv := hw.bits (le_max_left 16 a) hbn
    (hq.mono (boost_error hb) (extra_bit _)).uniform
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_max_right 16 a)
    (Nat.cast_nonneg n))).trans (hv.trans ?_)
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) L]

end SparseCounting
