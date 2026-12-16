import SparseCounting.Counting
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From real concentration intervals to the counting theorem

A closed interval of radius r has integer span at most ⌊2r⌋. This avoids
paying any additive overhead for slots with r < 1/2.
-/

open Finset

namespace SparseCounting

/-- Number of base-p digits needed by the decoder at radius r. -/
noncomputable def reads (p : ℕ) (r : ℝ) := Nat.clog p (⌊2 * r⌋₊ + 1)

theorem reads_cost {p : ℕ} (hp : 2 ≤ p) (r : ℝ) :
    p ^ reads p r - 1 ≤ p * ⌊2 * r⌋₊ := by
  unfold reads
  by_cases h : ⌊2 * r⌋₊ = 0
  · simp [h]
  have h1 : 1 < ⌊2 * r⌋₊ + 1 := by omega
  have hl := Nat.pow_pred_clog_lt_self hp h1
  have he := Nat.succ_pred_eq_of_pos (Nat.clog_pos hp h1)
  calc
    _ ≤ p ^ Nat.clog p (⌊2 * r⌋₊ + 1) := Nat.sub_le _ _
    _ = p * p ^ (Nat.clog p (⌊2 * r⌋₊ + 1)).pred := by
      rw [← pow_succ']
      exact congrArg (fun t ↦ p ^ t) he.symm
    _ ≤ _ := Nat.mul_le_mul_left p (Nat.le_of_lt_succ hl)

theorem reads_cover {p v : ℕ} (hp : 2 ≤ p) {μ r : ℝ} (h : |(v : ℝ) - μ| ≤ r) :
    ⌈μ - r⌉₊ ≤ v ∧ v < ⌈μ - r⌉₊ + p ^ reads p r := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have ha : ⌈μ - r⌉₊ ≤ v := Nat.ceil_le.mpr (by linarith)
  have hw : v - ⌈μ - r⌉₊ ≤ ⌊2 * r⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_sub ha]
    linarith [Nat.le_ceil (μ - r)]
  have hl' : ⌊2 * r⌋₊ + 1 ≤ p ^ reads p r := Nat.le_pow_clog hp _
  exact ⟨ha, by omega⟩

theorem sqrt_le_twice (x : ℕ) : Real.sqrt (x : ℝ) ≤ 2 * (Nat.sqrt x : ℝ) := by
  by_cases he : x = 0
  · simp [he]
  have hpos := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero he)
  have h : x ≤ (2 * Nat.sqrt x) ^ 2 := (Nat.lt_succ_sqrt' x).le.trans
    (Nat.pow_le_pow_left (by omega) _)
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast h⟩

theorem reads_total {ι : Type} [Fintype ι] {p C x : ℕ} (hp : 2 ≤ p)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (h : ∑ i, r i ≤ C * Real.sqrt (x : ℝ)) :
    Layout.readCost p (fun i ↦ reads p (r i)) ≤ (4 * p * C) * Nat.sqrt x := by
  have hd : ∑ i, ⌊2 * r i⌋₊ ≤ 4 * C * Nat.sqrt x := by
    have hh : (∑ i, (⌊2 * r i⌋₊ : ℝ)) ≤ 4 * C * (Nat.sqrt x : ℝ) := by
      calc
        _ ≤ ∑ i, 2 * r i := Finset.sum_le_sum fun i _ ↦
          Nat.floor_le (mul_nonneg (by norm_num) (hr i))
        _ = 2 * ∑ i, r i := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * (C * (2 * (Nat.sqrt x : ℝ))) := by
          gcongr
          exact h.trans (mul_le_mul_of_nonneg_left (sqrt_le_twice x) (by positivity))
        _ = _ := by ring
    exact_mod_cast hh
  unfold Layout.readCost
  calc
    _ ≤ ∑ i, p * ⌊2 * r i⌋₊ := Finset.sum_le_sum fun i _ ↦ reads_cost hp _
    _ = p * ∑ i, ⌊2 * r i⌋₊ := (Finset.mul_sum _ _ _).symm
    _ ≤ p * (4 * C * Nat.sqrt x) := Nat.mul_le_mul_left p hd
    _ = _ := by ring

variable {p T C n A : ℕ} [hp : Fact p.Prime]

/-- The remaining estimate in terms of the actual integer entries. A draw
chooses the permutation and sample positions. Only the observed sample count
is used to select a center. All radii are fixed prior to the draw. -/
def CenteredAt (p T C n A : ℕ) [Fact p.Prime] : Prop :=
  ∃ (k : ℕ) (hn : n ≤ 2 ^ k) (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (σ : Ω → Equiv.Perm (Fin n)) (x : Ω → Fin (n / 64) → Fin n)
      (μ : Fin (n / 64 + 1) → (Layout.dyadic p T k).plan.Slot → ℝ)
      (r : (Layout.dyadic p T k).plan.Slot → ℝ),
    (∀ j, 0 ≤ r j) ∧ (∑ j, r j) ≤ C * Real.sqrt (↑(n * A) : ℝ) ∧
    ∀ z, 2 * 2 ^ A * failures (fun i ↦
      ¬ ∀ j, |((Layout.dyadic p T k).value (padding hn (σ i)) j z : ℝ) -
        μ (weight (z ∘ x i)) j| ≤ r j) ≤ Fintype.card Ω

theorem CenteredAt.windows (h : CenteredAt p T C n A) :
    WindowsAt p T (4 * p * C) n A := by
  classical
  obtain ⟨k, hn, Ω, fi, ne, σ, x, μ, r, hr, hsum, he⟩ := h
  refine ⟨k, hn, Ω, fi, ne, σ, x, fun _ t j ↦ ⌈μ t j - r j⌉₊,
    fun _ _ j ↦ reads p (r j), fun _ _ ↦ reads_total hp.out.two_le r hr hsum, ?_⟩
  intro z
  refine le_trans ?_ (he z)
  apply Nat.mul_le_mul_left
  unfold failures
  apply Finset.card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  intro hall
  exact hi (fun j ↦ reads_cover hp.out.two_le (hall j))

/-- A bound on total radius and a pointwise simultaneous concentration
estimate suffice for both degree and total log-sparsity. -/
theorem count_of_centers (hT : 2 ≤ T)
    (h : ∀ n A, T < n → 1 ≤ A → A < n → CenteredAt p T C n A)
    (n A : ℕ) (ha : 1 ≤ A) :
    Predicts p T n (2 ^ A) ((T + 2 * (4 * p * C)) * Nat.sqrt (n * A)) :=
  count_of_windows hT (fun n A hn ha hA ↦ (h n A hn ha hA).windows) n A ha

end SparseCounting
