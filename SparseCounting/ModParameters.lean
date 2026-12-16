import SparseCounting.SideCost

/-!
# Integer parameters for a small modulus

For a dyadic scale B choose the cutoff 4096 B^32. When the root
splits, the sample length ⌊n/B²⌋ is positive. There is only one
sample step here, since the joint counting theorem applies directly.
-/

noncomputable section
namespace SparseCounting

def modCutoff (b : ℕ) : ℕ := 2^(12 + 32*b)

theorem modCutoff_log (b : ℕ) : Nat.log 2 (modCutoff b) = 12 + 32*b :=
  Nat.log_pow (by decide) _

theorem modCutoff_large (b : ℕ) : 4096 ≤ modCutoff b :=
  Nat.pow_le_pow_right (n := 2) (i := 12) (by decide) (Nat.le_add_right _ _)

theorem modCutoff_sample (b : ℕ) : 2 * (2^b)^2 ≤ modCutoff b := by
  rw [← pow_mul, ← pow_succ', modCutoff]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem modCutoff_root (b : ℕ) : ((↑(2^b : ℕ) : ℝ)^2) ≤ root16 (modCutoff b) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (root16_nonneg _) (by decide : 16 ≠ 0)).mp
  rw [root16_pow]
  have h : ((2^b : ℕ)^2)^16 ≤ modCutoff b := by
    rw [← pow_mul, ← pow_mul, modCutoff]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast h

theorem mod_sample_bounds {n B : ℕ} (hb : 1 ≤ B) (hn : B^2 ≤ n) :
    0 < n / B^2 ∧ n ≤ 2 * (n / B^2) * B^2 := by
  have h : 0 < B^2 := by positivity
  have hm := Nat.div_pos hn h
  have hl := Nat.le_mul_of_pos_left (B^2) hm
  have hu := Nat.lt_div_mul_self h hn
  rw [Nat.mul_assoc]
  omega

/-- Cost parameter for the inner predictor at precision A + 1. -/
theorem mod_sample_degree {m n A B q : ℕ} (ha : 1 ≤ A) (hb : 1 ≤ B) (hm : m * B^2 ≤ n)
    (hH : Real.sqrt n * Real.sqrt A ≤ 2 * B * (q : ℝ)) :
    Nat.sqrt (m * (A+1)) ≤ 4 * q := by
  have hb' : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hm' : (m : ℝ) * (B : ℝ)^2 ≤ n := by exact_mod_cast hm
  have hma : (↑(m * (A+1) : ℕ) : ℝ) ≤ (m : ℝ) * (4 * (A : ℝ)) := by
    push_cast
    have ha' : (1 : ℝ) ≤ A := by exact_mod_cast ha
    gcongr
    linarith
  have hu : (Nat.sqrt (m*(A+1)) : ℝ)^2 ≤ (↑(m*(A+1) : ℕ) : ℝ) := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le _
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hH
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  suffices (Nat.sqrt (m*(A+1)) : ℝ) ≤ 4 * (q : ℝ) by exact_mod_cast this
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  apply le_of_mul_le_mul_right _ (pow_pos hb' 2)
  calc
    _ ≤ (m * (4 * (A : ℝ))) * B^2 :=
      mul_le_mul_of_nonneg_right (hu.trans hma) (by positivity)
    _ = 4 * ((m * (B : ℝ)^2) * A) := by ring
    _ ≤ 4 * ((n : ℝ) * A) := by gcongr
    _ ≤ 4 * (2 * B * (q : ℝ))^2 := by gcongr
    _ = _ := by ring

end SparseCounting
