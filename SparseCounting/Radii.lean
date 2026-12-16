import SparseCounting.ScaleBounds
import SparseCounting.Intervals

/-!
# Total radius for the sampling step

Use the radii of Lemma 5 with m = ⌊n/64⌋ and C = 100. Lemma 4 controls
their sum. The proof of coverage is in CountBound.
-/

noncomputable section
open Finset

namespace SparseCounting

/-- Radius assigned to a slot before drawing the random permutation and sample. -/
def Plan.radius (t : Plan) (k n A : ℕ) (j : t.Slot) : ℝ :=
  100 * t.sigma k j * (Real.sqrt (A + (t.label k j : ℝ)) +
    Real.sqrt (((n : ℝ) * A) / ↑(n / 64 : ℕ)))

theorem Plan.radius_nonneg (t : Plan) (k n A : ℕ) (j : t.Slot) :
    0 ≤ t.radius k n A j := by
  have hs := t.sigma_nonneg k j
  unfold radius
  positivity

theorem sample_sqrt_le {n : ℕ} (hn : 128 ≤ n) (A : ℕ) :
    Real.sqrt (((n : ℝ) * A) / ↑(n / 64 : ℕ)) ≤ 12 * Real.sqrt A := by
  have hm : 0 < (↑(n / 64 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n / 64 by omega)
  have hc : (n : ℝ) ≤ 144 * ↑(n / 64 : ℕ) := by
    exact_mod_cast (show n ≤ 144 * (n / 64) by omega)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (div_le_iff₀ hm).mpr ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg A)).trans_eq (by ring)

theorem Plan.radius_le (t : Plan) (k : ℕ) {n A : ℕ} (hn : 128 ≤ n) (ha : 1 ≤ A)
    (j : t.Slot) :
    t.radius k n A j ≤ 1300 * Real.sqrt A * (t.sigma k j * t.labelWeight k j) := by
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast ha
  have hw : 1 ≤ t.labelWeight k j := by
    unfold labelWeight
    exact Real.one_le_sqrt.mpr (by simp)
  have hx : Real.sqrt (A + (t.label k j : ℝ)) ≤ Real.sqrt A * t.labelWeight k j := by
    unfold labelWeight
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [Nat.cast_nonneg (α := ℝ) (t.label k j)]
  have hy := (sample_sqrt_le hn A).trans
    (le_mul_of_one_le_right (by positivity) hw)
  unfold radius
  exact (mul_le_mul_of_nonneg_left (add_le_add hx hy)
    (mul_nonneg (by norm_num) (t.sigma_nonneg k j))).trans_eq (by ring)

/-- The least dyadic padding costs less than a factor two in length. -/
theorem root_padding {n : ℕ} (hn : 1 < n) : 2 ^ Nat.clog 2 n < 2 * n := by
  have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
  have hs := Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) hn)
  calc
    _ = 2 * 2 ^ (Nat.clog 2 n).pred := by
      rw [← pow_succ']
      exact congrArg (fun a ↦ 2 ^ a) hs.symm
    _ < _ := Nat.mul_lt_mul_of_pos_left h (by decide)

theorem rootSize_padding {n : ℕ} (hn : 1 < n) :
    rootSize (Nat.clog 2 n) ≤ 2 * Real.sqrt n := by
  have h : (2 : ℝ) ^ Nat.clog 2 n ≤ 2 * n := by exact_mod_cast (root_padding hn).le
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, h.trans ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- One integer constant for all input sizes and accuracies. -/
def radiusConstant (p : ℕ) : ℕ := ⌈2600 * (1 + scaleConstant p)⌉₊

variable {p T n A : ℕ} [hp : Fact p.Prime]

theorem Layout.radius_sum (hT : 1 ≤ T) (hn : 128 ≤ n) (ha : 1 ≤ A) :
    let k := Nat.clog 2 n
    let t := (Layout.dyadic p T k).plan
    ∑ j, t.radius k n A j ≤ radiusConstant p * Real.sqrt (↑(n * A) : ℝ) := by
  intro k t
  have hc := scaleConstant_nonneg p
  have ht : t.mass k ≤ (1 + scaleConstant p) * (2 * Real.sqrt n) :=
    (Layout.mass_bound hT k).trans (mul_le_mul_of_nonneg_left
      (rootSize_padding (by omega)) (by positivity))
  calc
    _ ≤ 1300 * Real.sqrt A * t.mass k := by
      rw [Plan.mass, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ t.radius_le k hn ha j
    _ ≤ 1300 * Real.sqrt A * ((1 + scaleConstant p) * (2 * Real.sqrt n)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = 2600 * (1 + scaleConstant p) * Real.sqrt (↑(n * A) : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul (by positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.sqrt_nonneg _)

/-- Simultaneous coverage for each fixed input at the prescribed radii,
with shortest dyadic padding and sample length ⌊n/64⌋. -/
def Covers (p T n A : ℕ) [Fact p.Prime] : Prop :=
  let k := Nat.clog 2 n
  let L := Layout.dyadic p T k
  let hn : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) _
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (σ : Ω → Equiv.Perm (Fin n)) (x : Ω → Fin (n / 64) → Fin n)
      (m : Fin (n / 64 + 1) → L.plan.Slot → ℝ),
    ∀ z, 2 * 2 ^ A * failures (fun i ↦
      ¬ ∀ j, |(L.value (padding hn (σ i)) j z : ℝ) - m (weight (z ∘ x i)) j| ≤
        L.plan.radius k n A j) ≤ Fintype.card Ω

theorem Covers.centered (hc : Covers p T n A) (hT : 1 ≤ T) (hn : 128 ≤ n) (ha : 1 ≤ A) :
    CenteredAt p T (radiusConstant p) n A := by
  obtain ⟨Ω, fi, ne, σ, x, m, he⟩ := hc
  let k := Nat.clog 2 n
  let t := (Layout.dyadic p T k).plan
  exact ⟨k, Nat.le_pow_clog (by decide) _, Ω, fi, ne, σ, x, m, t.radius k n A,
    t.radius_nonneg k n A, Layout.radius_sum hT hn ha, he⟩

/-- The coverage estimate of Lemma 5 suffices for the counting upper
bound. There is no additional assumption on the total radius. -/
theorem count_of_coverage (hT : 128 ≤ T)
    (hc : ∀ n A, T < n → 1 ≤ A → A < n → Covers p T n A)
    (n A : ℕ) (ha : 1 ≤ A) :
    Predicts p T n (2 ^ A) ((T + 2 * (4 * p * radiusConstant p)) * Nat.sqrt (n * A)) :=
  count_of_centers (by omega) (fun n A hn hA h ↦
    (hc n A hn hA h).centered (by omega) (by omega) hA) n A ha

end SparseCounting
