import SparseCounting.ModCoverage

/-!
# Cost of the side slots

Use a scale B with √(nA) ≤ 2Bq. A sample of order n/B² increases
the radii by a factor of order B. A cutoff with sixteenth root at
least B² pays for both this increase and the ratio √(nA)/q.
-/

noncomputable section
open Finset
namespace SparseCounting

variable {n m A B T : ℕ}

theorem mod_sample_sqrt (hm : 0 < m) (h : n ≤ 2 * m * B^2) (A : ℕ) :
    Real.sqrt ((n : ℝ) * A / m) ≤ 2 * B * Real.sqrt A := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn : (n : ℝ) ≤ 2 * m * (B : ℝ)^2 := by exact_mod_cast h
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (div_le_iff₀ hm').mpr ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (2 * m * (B : ℝ)^2) * A := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)
    _ ≤ _ := by nlinarith [show 0 ≤ (m : ℝ) * B^2 * A by positivity]

theorem Plan.modRadius_le (t : Plan) (k : ℕ) (ha : 1 ≤ A) (hb : 1 ≤ B) (hm : 0 < m)
    (h : n ≤ 2 * m * B^2) (j : t.Slot) :
    t.modRadius k n m A j ≤
      48 * B * Real.sqrt A * (t.sigma k j * t.labelWeight k j) := by
  have ha' : (1 : ℝ) ≤ A := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ B := by exact_mod_cast hb
  have hw : 1 ≤ t.labelWeight k j := Real.one_le_sqrt.mpr (by simp)
  have hu : Real.sqrt (A + (t.label k j : ℝ)) ≤ Real.sqrt A * t.labelWeight k j := by
    unfold labelWeight
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [Nat.cast_nonneg (α := ℝ) (t.label k j)]
  have hu' := hu.trans (le_mul_of_one_le_left (by unfold labelWeight; positivity) hb')
  have hv := (mod_sample_sqrt hm h A).trans (le_mul_of_one_le_right (by positivity) hw)
  unfold modRadius
  exact (mul_le_mul_of_nonneg_left (add_le_add hu' hv)
    (mul_nonneg (by norm_num) (t.sigma_nonneg k j))).trans_eq (by ring)

namespace Layout

variable {p : ℕ} [hp : Fact p.Prime]

open scoped Classical in
theorem side_radius_sum (hT : 1 ≤ T) (hn : 1 < n) (ha : 1 ≤ A) (hb : 1 ≤ B)
    (hm : 0 < m) (h : n ≤ 2 * m * B^2) (ht : (B : ℝ)^2 ≤ root16 T)
    {q : ℕ} (hH : Real.sqrt n * Real.sqrt A ≤ 2 * B * (q : ℝ)) :
    let k := Nat.clog 2 n
    let t := (dyadic p T k).plan
    ∑ j ∈ univ.erase t.mainSlot, t.modRadius k n m A j ≤
      192 * scaleConstant p * q := by
  classical
  intro k t
  have hc := scaleConstant_nonneg p
  have hb' : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have ht' := (pow_pos hb' 2).trans_le ht
  calc
    _ ≤ 48 * B * Real.sqrt A * t.sideMass k := by
      rw [Plan.sideMass, mul_sum]
      exact sum_le_sum fun j _ ↦ t.modRadius_le k ha hb hm h j
    _ ≤ 48 * B * Real.sqrt A * (scaleConstant p * rootSize k / root16 T) :=
      mul_le_mul_of_nonneg_left (scale_bounds hT k).2 (by positivity)
    _ ≤ 48 * B * Real.sqrt A * (scaleConstant p * (2 * Real.sqrt n) / (B : ℝ)^2) := by
      gcongr
      exact rootSize_padding hn
    _ = 96 * scaleConstant p * (Real.sqrt n * Real.sqrt A) / B := by field_simp; ring
    _ ≤ 96 * scaleConstant p * (2 * B * q) / B := by gcongr
    _ = _ := by field_simp; ring

theorem mod_cost (hT : 1 ≤ T) (hn : 1 < n) (ha : 1 ≤ A) (hb : 1 ≤ B)
    (hm : 0 < m) (h : n ≤ 2 * m * B^2) (ht : (B : ℝ)^2 ≤ root16 T)
    {e : ℕ} (hH : Real.sqrt n * Real.sqrt A ≤ 2 * B * (p : ℝ)^e) :
    let k := Nat.clog 2 n
    let t := (dyadic p T k).plan
    (readCost p (t.modReads p e (t.modRadius k n m A)) : ℝ) ≤
      (1 + 384 * p * scaleConstant p) * (p : ℝ)^e := by
  intro k t
  refine (t.modReads_cost hp.out.two_le e _ (t.modRadius_nonneg k n m A)).trans ?_
  have hs := side_radius_sum (p := p) hT hn ha hb hm h ht
    (q := p^e) (by simpa only [Nat.cast_pow] using hH)
  rw [Nat.cast_pow] at hs
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity))).trans_eq (by ring)

end Layout
end SparseCounting
