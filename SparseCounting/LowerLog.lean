import SparseCounting.LowerParameters

/-!
# Recovering the factor 1 + log₂(H/D) from the survival probability
-/

noncomputable section
namespace SparseCounting
variable {m n s h : ℕ} {D H : ℝ}

theorem residue_log_large (hm : 0 < m) (hd : 0 < D) (hdH : D ≤ H)
    (hr : 128 * m * H ≤ n * D) (hh : 1 ≤ h) (hl : D ≤ 131072 * h)
    (hs : ((n : ℝ)/m)^h ≤ 20*s) :
    D * (1 + Real.logb 2 (H/D)) ≤ 196608 * Real.logb 2 s := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : 1 ≤ H/D := (one_le_div hd).mpr hdH
  have hx' : 0 < H/D := zero_lt_one.trans_le hx
  have hratio : 2^7 * (H/D) ≤ (n : ℝ)/m := by
    rw [le_div_iff₀ hm', ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hd]
    linarith
  have hp : 0 < 2^7 * (H/D) := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hp hratio
  rw [Real.logb_mul (by norm_num) hx'.ne', log_two_pow] at hlog
  push_cast at hlog
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h2 := (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg h)).trans
    (log_size (hp.trans_le hratio) hs)
  have h3 : (h : ℝ) * (1 + Real.logb 2 (H/D)) ≤ Real.logb 2 s := by linarith
  have hx0 := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx
  exact (mul_le_mul_of_nonneg_right (by linarith : D ≤ 196608*h)
    (by positivity : 0 ≤ 1 + Real.logb 2 (H/D))).trans (by linarith)

theorem residue_log_small (hn : 1024 ≤ n) (hd : 1 ≤ D) (hl : D ≤ 65536)
    (hdH : D ≤ H) (hH : H ≤ n) (hs : (n : ℝ) ≤ 20*s) :
    D * (1 + Real.logb 2 (H/D)) ≤ 196608 * Real.logb 2 s := by
  have hn' : (2 : ℝ)^10 ≤ n := by exact_mod_cast hn
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2^10) hn'
  rw [log_two_pow] at hlog
  push_cast at hlog
  have hx : 1 ≤ H/D := (one_le_div (by linarith : 0 < D)).mpr hdH
  have hr : H/D ≤ n := (div_le_self (by linarith) hd).trans hH
  have hb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (zero_lt_one.trans_le hx) hr
  have hc := log_size (by linarith : (0 : ℝ) < n)
    (by simpa using hs : (n : ℝ)^1 ≤ 20*s)
  push_cast at hc
  have hx0 := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx
  exact (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 1 + Real.logb 2 (H/D))).trans
    (by linarith)

end SparseCounting
