import SparseCounting.ResidueTest
import SparseCounting.LowerLog

/-!
# Matching lower bounds for simultaneous residue indicators

A test on a consecutive set of residues yields majority on a central
band. The restriction and averaging argument uses no relation between
the modulus and the characteristic of the field.
-/

noncomputable section
namespace SparseCounting

variable {K : Type*} [Field K] {Ω : Type*}
variable {n q d s : ℕ} {a : ℝ}

/-- For a small value of D a single free bit already forces linear size. -/
theorem unit_obstruction (P : Ω → Table n K) (hd : ∀ i, (P i).DegreeLE d)
    (hs : ∀ i, (P i).size ≤ s) (hn : 2 ≤ n) (hq : 2 ≤ q) (ha : Real.logb 2 3 ≤ a)
    (he : TestBound (fun i z ↦ ¬ (P i).CorrectMod q z) ((2 : ℝ)^(-a))) :
    1 ≤ d ∧ (n : ℝ) ≤ 20*s := by
  let _ : NeZero n := ⟨by omega⟩
  have herr := he.mono (bad := fun i z ↦ ¬ (P i).CorrectMod q z)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ha)) (fun _ _ ↦ id)
  have h := mod_obstruction (m := 1) (h := 1) P hd hs herr (by decide) (by omega) le_rfl
    (by push_cast; linarith [log_three_bounds.2]) (Or.inl hq) hn le_rfl (Or.inr ⟨rfl,rfl⟩)
  simpa using h

/-- Theorem 2, lower bound. Both bounds hold for the same predictor
over any field, for every integer modulus q ≥ 2. Here s counts the
total number of terms across all output polynomials in a draw. -/
theorem residues_of_tests (P : Ω → Table n K) (hd : ∀ i, (P i).DegreeLE d)
    (hs : ∀ i, (P i).size ≤ s) (hn : 1024 ≤ n) (hq : 2 ≤ q)
    (ha : Real.logb 2 3 ≤ a) (hu : a ≤ n)
    (he : TestBound (fun i z ↦ ¬ (P i).CorrectMod q z) ((2 : ℝ)^(-a))) :
    let H := Real.sqrt (n*a)
    let D := min (q : ℝ) H
    D ≤ 131072 * d ∧ D * (1 + Real.logb 2 (H/D)) ≤ 196608 * Real.logb 2 s := by
  intro H D
  let _ : NeZero n := ⟨by omega⟩
  have ha1 := log_three_bounds.1.trans ha
  obtain ⟨hhl,hhu,hhe⟩ := height_bounds ha hu
  have hdq : D ≤ q := min_le_left _ _
  have hdH : D ≤ H := min_le_right _ _
  have hd1 : 1 ≤ D := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact le_min (by exact_mod_cast (show 1 ≤ q by omega)) ((Real.one_le_sqrt.mpr hn1).trans hhl)
  have hd0 : 0 < D := zero_lt_one.trans_le hd1
  rcases le_total D 65536 with hsmall | hlarge
  · obtain ⟨hd',hs'⟩ := unit_obstruction P hd hs (by omega) hq ha he
    refine ⟨?_, residue_log_small hn hd1 hsmall hdH hhu hs'⟩
    have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd'
    linarith
  let m := freeCount D a
  let h := ⌊D/65536⌋₊
  obtain ⟨hl,hl',hb⟩ := free_bounds hlarge ha1
  change D ≤ 256 * (m : ℝ) at hl
  have hm' : (2 : ℝ) ≤ m := by linarith
  have hm : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  obtain ⟨hmn,hr⟩ := free_ratio ha1 hhe hhu (hd0.trans_le hdH) hd0 hdH hb
  obtain ⟨hh,hh',hhdeg,hscale⟩ := free_degree ha1 hlarge (hdH.trans hhu) hl hl'
  have he' := he.mono (bad := fun i z ↦ ¬ (P i).CorrectMod q z)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (min_le_left a (m : ℝ))))
    (fun _ _ ↦ id)
  have ha' : Real.logb 2 3 ≤ min a (m : ℝ) := le_min ha (log_three_bounds.2.trans hm')
  have hu' : min a (m : ℝ) ≤ 3*m := (min_le_right _ _).trans (by linarith)
  obtain ⟨hdeg,hsize⟩ := mod_obstruction (h := h) P hd hs he' hm hmn ha' hu'
    (free_band hd0.le hdq hm hb) hh' hh (Or.inl hhdeg)
  exact ⟨hscale.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg) (by norm_num)),
    residue_log_large hm hd0 hdH hr hh hscale hsize⟩

end SparseCounting
