import SparseCounting.ModChoice

/-!
# The joint residue upper bound

The constant is uniform in n, the prime power q and the accuracy.
All outputs share one draw and one budget for the total number of terms.
-/

noncomputable section
namespace SparseCounting

variable {p T n q u : ℕ} [hp : Fact p.Prime]

theorem PredictsMod.real_error {a : ℝ} (h : PredictsMod p T n q (2^⌈a⌉₊) u) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Table n (ZMod p)),
      (∀ i, (P i).size ≤ 2 ^ ((Nat.log 2 T + 4101) * u)) ∧
      (∀ i, (P i).DegreeLE u) ∧
      ∀ z, chance (fun i ↦ ¬ (P i).CorrectMod q z) ≤ (2 : ℝ)^(-a) := by
  obtain ⟨Ω, fi, ne, P, hs, hd, he⟩ := h
  refine ⟨Ω, fi, ne, P, hs, hd, ?_⟩
  intro z
  have herr := (chance_spec _ _).mpr (he z)
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← one_div, le_div_iff₀ (by positivity),
    mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (chance_nonneg _)) herr
  push_cast
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)

/-- Theorem 2, upper bound. For q = p^e and D = min(q, √(n a)), one
finite distribution simultaneously predicts every residue with degree
Oₚ(D) and total log-sparsity Oₚ(D(1 + log₂(√(n a)/D))). The result also
holds at e = 0 and for accuracy exceeding n. -/
theorem residue_upper (p : ℕ) [Fact p.Prime] :
    ∃ C : ℝ, 0 < C ∧ ∀ (n e : ℕ) (a : ℝ), 0 < n → 1 ≤ a →
      let q := p^e
      let H := Real.sqrt (n * a)
      let D := min (q : ℝ) H
      ∃ (u v : ℕ) (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Table n (ZMod p)),
        (u : ℝ) ≤ C * D ∧ (v : ℝ) ≤ C * D * (1 + Real.logb 2 (H/D)) ∧
        (∀ i, (P i).size ≤ 2^v) ∧ (∀ i, (P i).DegreeLE u) ∧
        ∀ z, chance (fun i ↦ ¬ (P i).CorrectMod q z) ≤ (2 : ℝ)^(-a) := by
  have hc : 0 < modDegree p := zero_lt_one.trans_le (modDegree_one p)
  refine ⟨4145 * modDegree p, by positivity, ?_⟩
  intro n e a hn ha q H D
  obtain ⟨T, u, hu, hlog, hP⟩ := mod_choice (p := p) hn e ha
  have hd : D = min ((p : ℝ)^e) H := by simp only [D, q, Nat.cast_pow]
  rw [← hd] at hu hlog
  obtain ⟨Ω, fi, ne, P, hs, hdeg, he⟩ := hP.real_error (a := a)
  refine ⟨u, (Nat.log 2 T + 4101) * u, Ω, fi, ne, P, ?_, ?_, hs, hdeg, he⟩
  · have hd0 : 0 ≤ D := le_min (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    exact hu.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hc.le (by norm_num)) hd0)
  · rw [Nat.cast_mul]
    exact (mul_le_mul hlog hu (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hlog)).trans_eq
      (by ring)

end SparseCounting
