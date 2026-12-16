import SparseCounting.SmallModulus
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Choosing the cutoff for real accuracy

Round the ratio H/q up to a power of two only in the small-modulus
branch. In the other branch, grouping the ordinary count indicators
keeps the constant cutoff.
-/

noncomputable section
namespace SparseCounting

theorem round_mod_height (n : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    Real.sqrt n * Real.sqrt (⌈a⌉₊ : ℝ) ≤ 2 * Real.sqrt (n * a) := by
  have ha' : 0 ≤ a := by linarith
  have hu : (⌈a⌉₊ : ℝ) ≤ 4 * a := by linarith [Nat.ceil_lt_add_one ha']
  rw [Real.sqrt_mul (Nat.cast_nonneg n)]
  have hh : Real.sqrt (⌈a⌉₊ : ℝ) ≤ 2 * Real.sqrt a := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, Real.sq_sqrt ha']
    exact ⟨by positivity, by linarith⟩
  exact (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans_eq (by ring)

theorem choose_mod_scale {H q : ℝ} (hq : 0 < q) (h : q ≤ H) :
    ∃ b : ℕ, H ≤ (↑(2^b : ℕ) : ℝ) * q ∧
      (↑(Nat.log 2 (modCutoff b) + 4101 : ℕ) : ℝ) ≤
        4145 * (1 + Real.logb 2 (H/q)) := by
  let x := Real.logb 2 (H/q)
  have hr : 1 ≤ H/q := (one_le_div hq).mpr h
  have hx : 0 ≤ x := Real.logb_nonneg (by norm_num) hr
  refine ⟨⌈x⌉₊, ?_, ?_⟩
  · apply (div_le_iff₀ hq).mp
    have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_ceil x)
    rw [Real.rpow_natCast, show (2 : ℝ)^x = H/q from
      Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le hr)] at hle
    push_cast
    exact hle
  · rw [modCutoff_log]
    push_cast
    change 12 + 32 * (⌈x⌉₊ : ℝ) + 4101 ≤ 4145 * (1+x)
    linarith [Nat.ceil_lt_add_one hx]

variable {p n : ℕ} [hp : Fact p.Prime]

/-- The cost and cutoff for either branch, measured using the unrounded
height. The error probability is at most 2 to the minus ceiling of a. -/
theorem mod_choice (hn : 0 < n) (e : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    let H := Real.sqrt (n * a)
    let D := min ((p : ℝ)^e) H
    ∃ T u : ℕ, (u : ℝ) ≤ modDegree p * D ∧
      (↑(Nat.log 2 T + 4101 : ℕ) : ℝ) ≤ 4145 * (1 + Real.logb 2 (H/D)) ∧
      PredictsMod p T n (p^e) (2^⌈a⌉₊) u := by
  intro H D
  have ha' : 1 ≤ ⌈a⌉₊ := by exact_mod_cast ha.trans (Nat.le_ceil _)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hh : 0 < H := by
    have ha0 : 0 < a := by linarith
    unfold H
    positivity
  rcases le_total H ((p : ℝ)^e) with h | h
  · have hd : D = H := min_eq_right h
    let u := fullDegree p * Nat.sqrt (n * ⌈a⌉₊)
    refine ⟨4096, u, ?_, ?_, (counting (by decide : 128 ≤ 4096) n _ ha').modulo _⟩
    · rw [hd]
      unfold u
      rw [Nat.cast_mul]
      calc
        _ ≤ (fullDegree p : ℝ) * (2 * H) :=
          mul_le_mul_of_nonneg_left (sqrt_round_up n ha) (Nat.cast_nonneg _)
        _ = 2 * fullDegree p * H := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by linarith [modDegree_ge p, Nat.cast_nonneg (α := ℝ) (fullDegree p)]) hh.le
    · rw [hd, div_self hh.ne', Real.logb_one, show Nat.log 2 4096 = 12 by decide]
      norm_num
  · have hd : D = (p : ℝ)^e := min_eq_left h
    obtain ⟨b, hb, hlog⟩ := choose_mod_scale (pow_pos hp' e) h
    have hH := (round_mod_height n ha).trans (mul_le_mul_of_nonneg_left hb
      (by norm_num : (0 : ℝ) ≤ 2))
    rw [← mul_assoc] at hH
    obtain ⟨u, hu, hP⟩ := small_modulus (p := p) ha' e b hH
    rw [hd]
    exact ⟨modCutoff b, u, hu, hlog, hP⟩

end SparseCounting
