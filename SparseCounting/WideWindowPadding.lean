import SparseCounting.WideWindowCrossing

/-!
# Padding to arbitrary side lengths

Take any sufficiently large multiple of the common denominator as a
starting point. For each large target use the first admissible crossing.
The chosen parameter is at most (clog₂ n + 1)² and the excess in side
length costs a fixed polynomial in clog₂ n + 1.
-/

noncomputable section
open Real
namespace SparseCounting.Wide.Window.Padding

variable {a b c d α : ℝ} {N W : ℕ → ℕ} {n j Δ D : ℕ}

theorem side_bound (ha : 0 < a) (hb : 0 ≤ b) (hn : 1 < n) (hp : 0 < N j)
    (hD : a*Δ/log 2 + 4*b ≤ (D:ℝ))
    (hj : j+1 ≤ (Nat.clog 2 n+1)^2)
    (hgap : log (N j) ≤ log n + (a*Δ + 2*b*log ((j:ℝ)+1))) :
    N j ≤ n*(Nat.clog 2 n+1)^D := by
  have hn' : 0 < n := by omega
  have hl : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn
  let L := (Nat.clog 2 n:ℝ)+1
  have hL : 2 ≤ L := by
    unfold L
    have h₁ : (1:ℝ) ≤ Nat.clog 2 n := by exact_mod_cast (show 1 ≤ Nat.clog 2 n from hl)
    linarith
  have hL' : 0 < L := by linarith
  have hlog₂ : 0 < log 2 := log_pos (by norm_num)
  have hlogL := log_le_log (by norm_num : (0:ℝ) < 2) hL
  have hlog : 0 ≤ log L := hlog₂.le.trans hlogL
  have h1 : a*Δ ≤ (a*Δ/log 2) * log L := by
    simpa only [div_mul_cancel₀ _ hlog₂.ne'] using
      mul_le_mul_of_nonneg_left hlogL (show 0 ≤ a*Δ/log 2 by positivity)
  have h2 : (j:ℝ)+1 ≤ L^2 := by unfold L; exact_mod_cast hj
  have h3 := log_le_log (by positivity) h2
  rw [log_pow,Nat.cast_ofNat] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2*b by positivity)
  have h5 := mul_le_mul_of_nonneg_right hD hlog
  have htarget : (N j:ℝ) ≤ n*L^D := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow]
    linarith
  unfold L at htarget
  exact_mod_cast htarget

/-- General padding theorem, allowing arbitrary fixed denominator step Δ.
The parameter j may also be required to exceed any prescribed threshold J. -/
theorem multiples (ha : 0 < a) (hb : 0 ≤ b) (hα : 0 ≤ α) (hc : α*a < c)
    (hΔ : 0 < Δ) {j₀ : ℕ}
    (hlaw : ∀ j : ℕ, j₀ ≤ j → Δ ∣ j → Law N a b j ∧ Law W c d j) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ J : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ j : ℕ, J ≤ j ∧ j₀ ≤ j ∧ Δ ∣ j ∧ j+1 ≤ (Nat.clog 2 n+1)^2 ∧
        n ≤ N j ∧ N j ≤ n*(Nat.clog 2 n+1)^D ∧ (n:ℝ)^α ≤ W j := by
  obtain ⟨D,hD⟩ := exists_nat_gt (a*Δ/log 2 + 4*b)
  refine ⟨D+2,by omega,fun J => ?_⟩
  obtain ⟨I,hI⟩ := regular (N := N) (W := W) ha hα hc b d
  let K := max J (max j₀ I)
  have hreg (j : ℕ) (hj : K ≤ j) (hd : Δ ∣ j) :=
    hI j (by unfold K at hj; omega) (hlaw j (by unfold K at hj; omega) hd).1
      (hlaw j (by unfold K at hj; omega) hd).2
  obtain ⟨r,hr⟩ := exists_nat_gt (exp (2/a + Δ))
  refine ⟨max (N (Δ*K)+2) r,fun n hn => ?_⟩
  have hn' : 1 < n := by omega
  have hnpos : 0 < n := by omega
  have hlarge : 2/a + Δ ≤ log n :=
    ((lt_log_iff_exp_lt (by positivity : (0:ℝ) < n)).mpr
      (hr.trans_le (Nat.cast_le.mpr (by omega)))).le
  obtain ⟨p,hp,hd,hprev,hnext⟩ := crossing ha hΔ
    (fun j hj hd => (hreg j hj hd).2.2.1) (show N (Δ*K) < n by omega)
  have hk : K ≤ p+Δ := by omega
  have hj₀ : j₀ ≤ p := by unfold K at hp; omega
  have hdiv := Nat.dvd_add hd (dvd_refl Δ)
  obtain ⟨hp₁,_,hp₂,_⟩ := hreg p hp hd
  obtain ⟨hj₁,hj₂,_,hwidth⟩ := hreg (p+Δ) hk hdiv
  have hidx := index_bound ha hnpos hlarge
    (hp₂.le.trans (log_le_log (by positivity) (Nat.cast_le.mpr hprev.le)))
  refine ⟨p+Δ,by unfold K at hp; omega,by omega,hdiv,hidx,hnext,?_,?_⟩
  · exact side_bound ha hb hn' hj₁
      (hD.le.trans (Nat.cast_le.mpr (by omega))) hidx
      (gap_bound hb hp₁ hprev (hlaw p hj₀ hd).1 (hlaw (p+Δ) (by omega) hdiv).1)
  · apply (log_le_log_iff (rpow_pos_of_pos (by positivity) α) (by positivity)).mp
    rw [log_rpow (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) (Nat.cast_le.mpr hnext)) hα).trans hwidth.le

theorem arbitrary (ha : 0 < a) (hb : 0 ≤ b) (hα : 0 ≤ α) (hc : α*a < c)
    {j₀ : ℕ} (hlaw : ∀ j : ℕ, j₀ ≤ j → Law N a b j ∧ Law W c d j) :
    ∃ D : ℕ, ∀ J : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ j : ℕ, J ≤ j ∧ j ≤ (Nat.clog 2 n+1)^D ∧
        n ≤ N j ∧ N j ≤ n*(Nat.clog 2 n+1)^D ∧ (n:ℝ)^α ≤ W j := by
  obtain ⟨D,hD,h⟩ := multiples ha hb hα hc (by decide : 0 < 1)
    (fun j hj _ => hlaw j hj)
  refine ⟨D,fun J => ?_⟩
  obtain ⟨n₀,hn₀⟩ := h J
  refine ⟨n₀,fun n hn => ?_⟩
  obtain ⟨j,hj,_,_,hidx,hrest⟩ := hn₀ n hn
  exact ⟨j,hj,(Nat.le_succ j).trans
    (hidx.trans (Nat.pow_le_pow_right (by omega) hD)),hrest⟩

end SparseCounting.Wide.Window.Padding
