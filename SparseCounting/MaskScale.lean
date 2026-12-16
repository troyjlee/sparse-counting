import SparseCounting.ResidueBound

/-!
# Choosing the prime power for the Walsh reduction

Fix a dyadic scale B depending only on p. The first p-power q above
H/B has B q between H and p H. At this scale the log-size budget fits
inside H/28, leaving room in the Fourier lower bound.
-/

noncomputable section
namespace SparseCounting

theorem square_le_pow_two {j : ℕ} (hj : 4 ≤ j) : j^2 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ 2]
    nlinarith

theorem mask_scale (p : ℕ) :
    ∃ j : ℕ, 28 * (12 + 32*(j : ℝ) + 4101) * modDegree p * p ≤ (↑(2^j : ℕ) : ℝ) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (max 4 (28 * 4145 * modDegree p * (p : ℝ)))
  have hg : (4 : ℝ) ≤ j := (le_max_left _ _).trans hj.le
  have hu := (le_max_right _ _).trans hj.le
  refine ⟨j,?_⟩
  have hd := modDegree_one p
  calc
    _ ≤ 28 * (4145*j) * modDegree p * p := by
      gcongr
      linarith
    _ = (28 * 4145 * modDegree p * p) * j := by ring
    _ ≤ (j : ℝ)*j := mul_le_mul_of_nonneg_right hu (by positivity)
    _ ≤ _ := by
      rw [← sq]
      exact_mod_cast square_le_pow_two (show 4 ≤ j by exact_mod_cast hg)

theorem mask_power {p B : ℕ} (hp : 1 < p) (hB : 0 < B) {H : ℝ} (hH : (B : ℝ) ≤ H) :
    ∃ e : ℕ, H ≤ B * (p : ℝ)^e ∧ B * (p : ℝ)^e ≤ p * H := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  let a := H/B
  let m := ⌈a⌉₊
  have ha : 1 ≤ a := (one_le_div hB').mpr hH
  have hm : a ≤ ((p^(Nat.clog p m) : ℕ) : ℝ) :=
    (Nat.le_ceil a).trans (Nat.cast_le.mpr (Nat.le_pow_clog hp m))
  push_cast at hm
  refine ⟨Nat.clog p m, ?_, ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hB').mp hm
  by_cases h : 1 < m
  · have hl : ((p : ℝ)^(Nat.clog p m).pred) < a := by
      exact_mod_cast (show (↑(p^(Nat.clog p m).pred : ℕ) : ℝ) < a from
        Nat.lt_ceil.mp (Nat.pow_pred_clog_lt_self hp h))
    have he : (Nat.clog p m).pred + 1 = Nat.clog p m := Nat.succ_pred_eq_of_pos (Nat.clog_pos hp h)
    have hm' := (lt_div_iff₀ hB').mp hl
    calc
      _ = p * ((p : ℝ)^(Nat.clog p m).pred * B) := by
        rw [← he, pow_succ, he]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm'.le (by positivity)
  · rw [Nat.clog_of_right_le_one (by omega : m ≤ 1),pow_zero,mul_one]
    exact hH.trans (le_mul_of_one_le_left (by linarith)
      (show (1 : ℝ) ≤ p by exact_mod_cast hp.le))

end SparseCounting
