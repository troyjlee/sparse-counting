import SparseCounting.ModParameters
import SparseCounting.CountBound

/-!
# A linear degree bound in the small modulus regime

The sample count is computed using cutoff 4096. Only the final lookup
uses a cutoff depending on the ratio between √(nA) and the modulus.
-/

noncomputable section
namespace SparseCounting

def fullDegree (p : ℕ) : ℕ := 4096 + 2 * (4 * p * radiusConstant p)

def modDegree (p : ℕ) : ℝ :=
  4 * fullDegree p + (1 + 384 * p * scaleConstant p)

theorem modDegree_ge (p : ℕ) : 4 * (fullDegree p : ℝ) + 1 ≤ modDegree p := by
  have hs := scaleConstant_nonneg p
  unfold modDegree
  linarith [show 0 ≤ 384 * (p : ℝ) * scaleConstant p by positivity]

theorem modDegree_one (p : ℕ) : 1 ≤ modDegree p := by
  linarith [modDegree_ge p, Nat.cast_nonneg (α := ℝ) (fullDegree p)]

variable {p n A B T : ℕ} [hp : Fact p.Prime]

theorem active_modulus (hT : 4096 ≤ T) (ht : (B : ℝ)^2 ≤ root16 T)
    (hn : 1 < n) (hroot : T < 2 ^ Nat.clog 2 n)
    (hb : 1 ≤ B) (hB : B^2 ≤ n) (ha : 1 ≤ A) (e : ℕ)
    (hH : Real.sqrt n * Real.sqrt A ≤ 2 * B * (p : ℝ)^e) :
    ∃ d : ℕ, (d : ℝ) ≤ modDegree p * (p : ℝ)^e ∧ PredictsMod p T n (p^e) (2^A) d := by
  let k := Nat.clog 2 n
  let m := n / B^2
  obtain ⟨hm, hnm⟩ := mod_sample_bounds hb hB
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hpad : n ≤ 2^k := Nat.le_pow_clog (by decide) _
  have hk : 4 ≤ k := by
    by_contra! h
    have h' : 2^k ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
    change T < 2^k at hroot
    omega
  let u := fullDegree p * Nat.sqrt (m * (A+1))
  have hP : Predicts p 4096 m (2 * 2^A) u := by
    rw [← pow_succ']
    exact counting (by decide) m (A+1) (by omega)
  have hd : (u : ℝ) ≤ 4 * fullDegree p * (p : ℝ)^e := by
    have h := mod_sample_degree ha hb (Nat.div_mul_le_self n (B^2)) (q := p^e)
      (by simpa only [Nat.cast_pow] using hH)
    have h' : (Nat.sqrt (m * (A+1)) : ℝ) ≤ 4 * (p : ℝ)^e := by exact_mod_cast h
    unfold u
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans_eq (by ring)
  have hD := Layout.mod_cost (p := p) (e := e) (show 1 ≤ T by omega) hn ha hb hm hnm ht hH
  refine ⟨_, ?_, Layout.covered_mod (by omega : 2 ≤ T) hT hpad (root_padding hn).le hk
    hroot ha e hP⟩
  rw [Nat.cast_add, modDegree, add_mul]
  exact add_le_add hd hD

/-- An integer-accuracy version with an explicit cutoff. Rounding the
ratio and the accuracy simultaneously is allowed in the premise. -/
theorem small_modulus (ha : 1 ≤ A) (e b : ℕ)
    (hH : Real.sqrt n * Real.sqrt A ≤ 2 * (↑(2^b : ℕ) : ℝ) * (p : ℝ)^e) :
    ∃ d : ℕ, (d : ℝ) ≤ modDegree p * (p : ℝ)^e ∧
      PredictsMod p (modCutoff b) n (p^e) (2^A) d := by
  let k := Nat.clog 2 n
  have hpad : n ≤ 2^k := Nat.le_pow_clog (by decide) _
  have hT := modCutoff_large b
  by_cases h : 2^k ≤ modCutoff b
  · refine ⟨_, ?_, Layout.leaf_mod (p := p) (by omega : 2 ≤ modCutoff b) hpad h e (2^A)⟩
    exact le_trans (by exact_mod_cast Nat.sub_le (p^e) 1 : (↑(p^e - 1 : ℕ) : ℝ) ≤ (p : ℝ)^e)
      (le_mul_of_one_le_left (by positivity) (modDegree_one p))
  have hn : 1 < n := by
    by_contra! h'
    have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl <;> simp [k] at h <;> omega
  have hB : (2^b)^2 ≤ n := by
    have hu : 2^k < 2*n := root_padding hn
    have h' := modCutoff_sample b
    omega
  exact active_modulus hT (modCutoff_root b) hn (lt_of_not_ge h)
    (Nat.one_le_pow _ _ (by decide)) hB ha e hH

end SparseCounting
