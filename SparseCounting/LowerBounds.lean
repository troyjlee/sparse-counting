import SparseCounting.MajorityLower
import SparseCounting.ResidueLower

/-!
# Pointwise lower bounds for probabilistic polynomials

The distribution is arbitrary. The field K is independent of the modulus.
The degree d and number s of terms are upper bounds for every realization.
For simultaneous outputs, s is the total across the entire table.
-/

noncomputable section
open MeasureTheory
namespace SparseCounting

variable {K : Type*} [Field K] {Ω : Type*} {n d s q : ℕ} {a : ℝ}

theorem Table.Correct.mod_succ {P : Table n K} {z : Bits n} (hc : P.Correct z) :
    P.CorrectMod (n+1) z := by
  apply (Table.correctMod_iff _ _ _).mpr
  intro j
  rw [hc, Nat.mod_eq_of_lt (weight z).isLt]
  simp only [Fin.val_inj]

theorem counting_of_tests (P : Ω → Table n K)
    (hd : ∀ i, (P i).DegreeLE d) (hs : ∀ i, (P i).size ≤ s)
    (hn : 1024 ≤ n) (ha : Real.logb 2 3 ≤ a) (hu : a ≤ n)
    (he : TestBound (fun i z ↦ ¬ (P i).Correct z) ((2 : ℝ)^(-a))) :
    Real.sqrt (n*a) ≤ 131072 * d ∧ Real.sqrt (n*a) ≤ 196608 * Real.logb 2 s := by
  have hx := residues_of_tests P hd hs hn (by omega : 2 ≤ n+1) ha hu
    (he.mono le_rfl (fun i z h hc ↦ h hc.mod_succ))
  obtain ⟨hl,hr,_⟩ := height_bounds ha hu
  have hh : 0 < Real.sqrt (n*a) :=
    (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < n)).trans_le hl
  have heq : min (↑(n+1 : ℕ) : ℝ) (Real.sqrt (n*a)) = Real.sqrt (n*a) :=
    min_eq_right (hr.trans (by push_cast; linarith))
  simpa only [heq, div_self hh.ne', Real.logb_one, add_zero, mul_one] using hx

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Lower bounds for a scalar predictor of majority over any field. -/
theorem majority_lower (P : Ω → Bits n → K) (hp : ∀ i, Sparse (P i) d s)
    (hn : 2^32 ≤ n) (ha : Real.logb 2 3 ≤ a) (hu : a ≤ n)
    (he : ∀ z, μ.real {i | P i z ≠ majority K z} ≤ (2 : ℝ)^(-a)) :
    Real.sqrt (n*a) ≤ 2048 * d ∧ Real.sqrt (n*a) ≤ 32768 * Real.logb 2 s :=
  majority_of_tests P hp hn ha hu (test_measure μ he)

/-- Full counting is the special case q = n + 1. -/
theorem counting_lower (P : Ω → Table n K) (hd : ∀ i, (P i).DegreeLE d)
    (hs : ∀ i, (P i).size ≤ s) (hn : 1024 ≤ n) (ha : Real.logb 2 3 ≤ a) (hu : a ≤ n)
    (he : ∀ z, μ.real {i | ¬ (P i).Correct z} ≤ (2 : ℝ)^(-a)) :
    Real.sqrt (n*a) ≤ 131072 * d ∧ Real.sqrt (n*a) ≤ 196608 * Real.logb 2 s :=
  counting_of_tests P hd hs hn ha hu (test_measure μ he)

/-- Theorem 2, lower bound for joint residue indicators. The modulus can
be any integer at least two, in particular a power of the characteristic. -/
theorem residue_lower (P : Ω → Table n K) (hd : ∀ i, (P i).DegreeLE d)
    (hs : ∀ i, (P i).size ≤ s) (hn : 1024 ≤ n) (hq : 2 ≤ q)
    (ha : Real.logb 2 3 ≤ a) (hu : a ≤ n)
    (he : ∀ z, μ.real {i | ¬ (P i).CorrectMod q z} ≤ (2 : ℝ)^(-a)) :
    let H := Real.sqrt (n*a)
    let D := min (q : ℝ) H
    D ≤ 131072 * d ∧ D * (1 + Real.logb 2 (H/D)) ≤ 196608 * Real.logb 2 s :=
  residues_of_tests P hd hs hn hq ha hu (test_measure μ he)

end SparseCounting
