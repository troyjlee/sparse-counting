import SparseCounting.WideWindowScoreBounds

/-!
# Quantitative rates of the X,Y,Z,Z polynomial product trees

The logarithmic score estimate has an explicit absolute constant.
The two copies of a tree used in the rectangular reduction have a
combined score exceeding α log(2N−1) whenever α < 1/2 and N is large.
-/

noncomputable section
open Real
namespace SparseCounting.Wide.Window.Score

def lower (n : ℝ) := (log (n+3) - log 4) / 4 - 1/2
def upper (n : ℝ) := log n / 4 + 2*(1-1/n)

theorem lower_step {n : ℝ} (hn : 1 ≤ n) :
    lower (n+1) ≤ lower n + 1/(4*n+12) := by
  have hn' : 0 < n := by linarith
  have hl := log_le_sub_one_of_pos (show 0 < (n+1+3)/(n+3) by positivity)
  rw [log_div (by positivity) (by positivity),
    show (n+1+3)/(n+3)-1 = 4*(1/(4*n+12)) by field_simp; ring] at hl
  unfold lower
  linarith

theorem upper_step {n : ℝ} (hn : 1 ≤ n) :
    upper n + (1/(4*n+4) + 32/((4*n)*(4*n+4))) ≤ upper (n+1) := by
  have hn' : 0 < n := by linarith
  have hl := log_le_sub_one_of_pos (show 0 < n/(n+1) by positivity)
  rw [log_div (by positivity) (by positivity),
    show n/(n+1)-1 = -4*(1/(4*n+4)) by field_simp; ring] at hl
  have hu : 2*(1-1/n) + 32/((4*n)*(4*n+4)) = 2*(1-1/(n+1)) := by
    field_simp
    ring
  unfold upper
  linarith

theorem bounds {n : ℕ} (hn : 0 < n) :
    below (bias (lower n)) (scores n) ∧ below (scores n) (bias (upper n)) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [below,bias,lower,upper,scores,iter]
  | succ n hn ih =>
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hp : (4:ℝ) ≤ 4*n := by linarith
    rw [scores_succ hn]
    push_cast
    exact ⟨(bias_mono (lower_step hn')).trans
        ((lower_cycle hp _).trans (reduced_mono hp ih.1)),
      ((reduced_mono hp ih.2).trans (upper_cycle hp _)).trans (bias_mono (upper_step hn'))⟩

theorem z_lower {n : ℕ} (hn : 0 < n) :
    (log n - log 4) / 4 - 1/2 ≤ (scores n).z := by
  refine le_trans ?_ (bounds hn).1.2.2
  change _ ≤ lower n
  have hl := log_le_log (by positivity : (0:ℝ) < n) (by linarith : (n:ℝ) ≤ n+3)
  unfold lower
  linarith

/-- An absolute constant for the score error at every positive length. -/
theorem z_error {n : ℕ} (hn : 0 < n) : |(scores n).z - log n / 4| ≤ 2 := by
  have hl := z_lower hn
  have hu : (scores n).z ≤ upper n := (bounds hn).2.2.2
  unfold upper at hu
  exact abs_le.mpr ⟨by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)],
    by linarith [show (0:ℝ) ≤ 1/n by positivity]⟩

/-- The paired score dominates every exponent below one half. -/
theorem eventually_paired {α : ℝ} (ha : 0 ≤ α) (hb : α < 1/2) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      α * log (↑(2*n-1 : ℕ) : ℝ) < 2 * (scores n).z := by
  let d := 1/2 - α
  let c := log 4 / 2 + 1 + α*log 2
  have hd : 0 < d := sub_pos.mpr hb
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (c/d))
  refine ⟨max N 2,le_max_right _ _,fun n hn => ?_⟩
  have hn' : 0 < n := by omega
  have hlarge : c/d < log n :=
    (lt_log_iff_exp_lt (by positivity : (0:ℝ) < n)).mpr
      (hN.trans_le (by exact_mod_cast (show N ≤ n by omega)))
  have hdim : log (↑(2*n-1 : ℕ) : ℝ) ≤ log 2 + log n := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by exact_mod_cast (show 0 < 2*n-1 by omega))
      (by exact_mod_cast (show 2*n-1 ≤ 2*n by omega))
  have hgap := (div_lt_iff₀ hd).mp hlarge
  unfold d c at hgap
  linarith [z_lower hn', mul_le_mul_of_nonneg_left hdim ha]

theorem exists_rate {α : ℝ} (ha : 0 ≤ α) (hb : α < 1/2) :
    ∃ n : ℕ, 2 ≤ n ∧ α < 2 * (scores n).z / log (↑(2*n-1 : ℕ) : ℝ) := by
  obtain ⟨n,hn,h⟩ := eventually_paired ha hb
  have hp : 0 < log (↑(2*n-1 : ℕ) : ℝ) :=
    log_pos (by exact_mod_cast (show 1 < 2*n-1 by omega))
  exact ⟨n,hn,(lt_div_iff₀ hp).mpr (h n le_rfl)⟩

end SparseCounting.Wide.Window.Score
