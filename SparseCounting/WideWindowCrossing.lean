import SparseCounting.WideWindowSlopes

/-!
# The first admissible size above a threshold

Only a lower bound on exponential growth is used to prove existence
of a crossing. Consecutive admissible indices differ by the fixed
common denominator Δ. No monotonicity assumption on N is needed.
-/

noncomputable section
open Real
namespace SparseCounting.Wide.Window.Padding

variable {a b : ℝ} {N : ℕ → ℕ} {n p Δ J : ℕ}

theorem crossing (ha : 0 < a) (hΔ : 0 < Δ)
    (hN : ∀ j : ℕ, J ≤ j → Δ ∣ j → (a/2)*j < log (N j))
    (hn : N (Δ*J) < n) :
    ∃ p : ℕ, J ≤ p ∧ Δ ∣ p ∧ N p < n ∧ n ≤ N (p+Δ) := by
  have hex : ∃ k : ℕ, n ≤ N (Δ*(J+k)) := by
    obtain ⟨k,hk⟩ := exists_nat_gt (log n / (a/2))
    let j := Δ*(J+k)
    have hj : J+k ≤ j := Nat.le_mul_of_pos_left _ hΔ
    have hg := hN j (by omega) (dvd_mul_right _ _)
    have hlog : log n < log (N j) := by
      apply lt_trans _ hg
      rw [mul_comm]
      exact (div_lt_iff₀ (by positivity : 0 < a/2)).mp
        (hk.trans_le (Nat.cast_le.mpr (by omega)))
    have hp : 0 < N j := Nat.pos_of_ne_zero (by
      intro he
      rw [he,Nat.cast_zero,log_zero] at hlog
      exact (not_lt.mpr (log_natCast_nonneg n)) hlog)
    refine ⟨k,le_of_not_gt fun hh => ?_⟩
    exact (not_le.mpr hlog)
      (log_le_log (by positivity) (Nat.cast_le.mpr (le_of_lt hh)))
  have hs := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero =>
    rw [he,add_zero] at hs
    exact (not_le.mpr hn hs).elim
  | succ k =>
    have hprev := Nat.find_min hex (m := k) (by omega)
    rw [he,← Nat.add_assoc,Nat.mul_succ] at hs
    exact ⟨Δ*(J+k),(Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hΔ),
      dvd_mul_right _ _,lt_of_not_ge hprev,hs⟩

theorem log_clog (hn : 0 < n) : log n ≤ (Nat.clog 2 n:ℝ) := by
  have hh := log_le_log (by positivity : (0:ℝ) < n)
    (Nat.cast_le.mpr (Nat.le_pow_clog (by decide : 1 < 2) n))
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at hh
  exact hh.trans (mul_le_of_le_one_right (by positivity)
    (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]))

theorem index_bound (ha : 0 < a) (hn : 0 < n) (hlarge : 2/a + Δ ≤ log n)
    (hp : (a/2)*p ≤ log n) :
    p+Δ+1 ≤ (Nat.clog 2 n+1)^2 := by
  let L := (Nat.clog 2 n:ℝ)
  have hl : log n ≤ L := log_clog hn
  have hL : 2/a ≤ L := (le_add_of_nonneg_right (Nat.cast_nonneg Δ)).trans (hlarge.trans hl)
  have hΔ : (Δ:ℝ) ≤ L :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ 2/a)).trans (hlarge.trans hl)
  have hp' : (p:ℝ) ≤ (2/a)*L := by
    field_simp
    linarith
  have hL' : 0 ≤ L := Nat.cast_nonneg _
  have hb := hp'.trans (mul_le_mul_of_nonneg_right hL hL')
  have ht : (p:ℝ)+Δ+1 ≤ (L+1)^2 := by linarith
  unfold L at ht
  exact_mod_cast ht

theorem gap_bound (hb : 0 ≤ b) (hp : 0 < N p) (hlt : N p < n)
    (h1 : Law N a b p) (h2 : Law N a b (p+Δ)) :
    log (N (p+Δ)) ≤ log n + (a*Δ + 2*b*log ((↑(p+Δ : ℕ):ℝ)+1)) := by
  have hprev := log_le_log (by positivity : (0:ℝ) < N p)
    (Nat.cast_le.mpr hlt.le)
  have hm := mul_le_mul_of_nonneg_left
    (log_le_log (by positivity : (0:ℝ) < p+1)
      (add_le_add_left (Nat.cast_le.mpr (Nat.le_add_right p Δ)) 1)) hb
  have hlo := (abs_le.mp h1).1
  have hhi := (abs_le.mp h2).2
  push_cast at hm hhi ⊢
  linarith

end SparseCounting.Wide.Window.Padding
