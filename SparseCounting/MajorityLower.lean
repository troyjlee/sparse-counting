import SparseCounting.LowerScale

/-!
# Matching degree and sparsity lower bounds for majority
-/

noncomputable section
namespace SparseCounting
variable {K : Type*} [Field K] {Ω : Type*}
variable {n m h d s : ℕ} {a : ℝ}

theorem majority_preserved {b : ℕ} (hb : m+b ≤ n) (ht : threshold m + b = threshold n)
    (σ : Equiv.Perm (Fin n)) (z : Bits m) :
    majority K (restrictBits b σ z) = majority K z := by
  simp only [majority, ones_restrict hb, ← ht, Nat.add_le_add_iff_right]

theorem majority_log {r : ℝ} (hr : 5/4 ≤ r) (hh : 32 ≤ (h : ℝ))
    (hs : r^h ≤ 20*s) : (h : ℝ) ≤ 16 * Real.logb 2 s := by
  have hr0 : 0 < r := by linarith
  have hpow : (2 : ℝ) ≤ r^4 :=
    (by norm_num : (2 : ℝ) ≤ (5/4)^4).trans (pow_le_pow_left₀ (by norm_num) hr _)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2^1) (by simpa only [pow_one] using hpow : (2 : ℝ)^1 ≤ r^4)
  rw [log_two_pow, Real.logb_pow] at hlog
  push_cast at hlog
  nlinarith [log_size hr0 hs]

/-- The conclusion uses worst-case degree and term count over all
realizations. It holds for any field and real accuracy in the stated range. -/
theorem majority_of_tests (P : Ω → Bits n → K) (hp : ∀ i, Sparse (P i) d s)
    (hn : 2^32 ≤ n) (ha : Real.logb 2 3 ≤ a) (hu : a ≤ n)
    (he : TestBound (fun i z ↦ P i z ≠ majority K z) ((2 : ℝ)^(-a))) :
    Real.sqrt (n*a) ≤ 2048 * d ∧ Real.sqrt (n*a) ≤ 32768 * Real.logb 2 s := by
  let _ : NeZero n := ⟨by omega⟩
  let m := n/2
  let b := threshold n - threshold m
  let H := Real.sqrt (n*a)
  let h := ⌊H/1024⌋₊
  have hm : 0 < m := by unfold m; omega
  have hb : m+b ≤ n := by unfold b threshold m; omega
  have ht : threshold m + b = threshold n := by unfold b threshold m; omega
  have hnm : (n : ℝ) ≤ 3*m := by exact_mod_cast (show n ≤ 3*m by unfold m; omega)
  obtain ⟨hl,hH,hq⟩ := height_bounds ha hu
  have hl' : 65536 ≤ H := by
    refine le_trans ?_ hl
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    exact_mod_cast (show 65536^2 ≤ n by omega)
  obtain ⟨hh0, hh, hlo⟩ := scale_floor (by norm_num : (0 : ℝ) < 1024)
    (by linarith : (1024 : ℝ) ≤ H)
  have hh' : (h : ℝ) ≤ H/1024 := hh
  have hh2 : 2*h ≤ n := by
    exact_mod_cast (show 2*(h : ℝ) ≤ n by change H ≤ n at hH; linarith)
  have hd : (h : ℝ) ≤ Real.sqrt (m*a)/256 := by
    have ha0 : 0 ≤ a := by linarith [log_three_bounds.1]
    have hs : H ≤ 4 * Real.sqrt (m*a) := by
      apply (sq_le_sq₀ (by unfold H; positivity) (by positivity)).mp
      change H ^ 2 = _ at hq
      rw [hq, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hnm ha0, show 0 ≤ (m : ℝ)*a by positivity]
    linarith
  have hx (σ : Equiv.Perm (Fin n)) :
      chance (fun z : Bits m ↦ majority K (restrictBits b σ z) ≠ majority K z) ≤
        (2 : ℝ)^(-a)/20 := by
    rw [chance_false _ (fun z ↦ not_not.mpr (majority_preserved hb ht σ z))]
    positivity
  obtain ⟨hdeg, hsize⟩ := restriction_obstruction P (majority K) hp he hb hh2 hm ha
    (hu.trans hnm) hh0 (Or.inl hd) hx
  have hr : 5/4 ≤ (n : ℝ)/↑(m+b : ℕ) := by
    rw [le_div_iff₀ (by positivity)]
    have h : 5*(m+b) ≤ 4*n := by unfold b threshold m; omega
    have h' : 5*(↑(m+b : ℕ) : ℝ) ≤ 4*n := by exact_mod_cast h
    linarith
  change H ≤ 2*1024*(h : ℝ) at hlo
  have hlog := majority_log hr (by linarith) hsize
  have hdeg' : (h : ℝ) ≤ d := by exact_mod_cast hdeg
  change H ≤ _ ∧ H ≤ _
  constructor <;> linarith

end SparseCounting
