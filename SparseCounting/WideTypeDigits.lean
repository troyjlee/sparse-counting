import SparseCounting.WideTypeBounds
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The two choices of digit length

The digit base is Mᵘ, and the short convolution axis has length Mᵗ.
Input-shared nodes use t = u+1 and output-shared nodes use t = u−1.
The width and grid size are integer powers with no rounding of Mᵗ.
-/

open Real
noncomputable section
namespace SparseCounting.Wide.Digits

def B (M u : ℕ) := M^u
def κ (M u h : ℕ) := Nat.clog (B M u) h
def V (M u t h : ℕ) := (M^t)^κ M u h
def R (M u t h : ℕ) := (B M u + M^t - 1)^κ M u h

variable {M u t h : ℕ}

theorem base_gt (hM : 1 < M) (hu : 0 < u) : 1 < B M u := Nat.one_lt_pow hu.ne' hM

theorem digits_le (hh : h ≤ B M u ^ M) : κ M u h ≤ M := Nat.clog_le_of_le_pow hh

theorem word_digits_le {ι : Type*} [DecidableEq ι] [Fintype ι] {n : ℕ}
    (hM : 0 < M) (hn : n ≤ M) (hm : Fintype.card ι ≤ B M u) (m : ι → ℕ) :
    κ M u (Fintype.card (TypeCount.Word n m)) ≤ M := by
  refine digits_le ((TypeCount.word_card_le n m).trans ?_)
  exact (Nat.pow_le_pow_left hm n).trans (Nat.pow_le_pow_right (pow_pos hM u) hn)

theorem box_bounds (hM : 1 < M) (hu : 0 < u) (hh : 0 < h) :
    h ≤ B M u ^ κ M u h ∧ B M u ^ κ M u h ≤ B M u * h := by
  have hB := base_gt hM hu
  refine ⟨Nat.le_pow_clog hB h, ?_⟩
  rcases Nat.eq_or_lt_of_le hh with he | he
  · change 1 = h at he
    rw [← he, κ, Nat.clog_one_right, pow_zero, mul_one]
    exact hB.le
  · have hk := Nat.clog_pos hB he
    rw [κ, ← Nat.succ_pred hk.ne', pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self hB he).le

theorem length_bound (hM : 1 < M) (ht : t ≤ u + 1) :
    B M u + M^t - 1 ≤ M^(2*u+2) := by
  have h0 : 0 < M := by omega
  calc
    _ ≤ M^(u+1) + M^(u+1) := (Nat.sub_le _ _).trans
      (Nat.add_le_add (Nat.pow_le_pow_right h0 (Nat.le_succ _)) (Nat.pow_le_pow_right h0 ht))
    _ = 2 * M^(u+1) := (two_mul _).symm
    _ ≤ M * M^(u+1) := Nat.mul_le_mul_right _ hM
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right h0 (by omega)

theorem degree_bound (hM : 1 < M) (hk : κ M u h ≤ M) :
    κ M u h * (B M u - 1)^2 ≤ M^(2*u+2) := by
  calc
    _ ≤ M * (M^u)^2 := Nat.mul_le_mul hk (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)

theorem legs_le (hM : 1 < M) (hu : 0 < u) (t h : ℕ) :
    h ≤ R M u t h ∧ V M u t h ≤ R M u t h := by
  have hB := base_gt hM hu
  have hT : 0 < M^t := pow_pos (by omega) _
  exact ⟨(Nat.le_pow_clog hB h).trans (Nat.pow_le_pow_left (by omega) _),
    Nat.pow_le_pow_left (by omega) _⟩

theorem V_pos (hM : 0 < M) (u t h : ℕ) : 0 < V M u t h :=
  pow_pos (pow_pos hM _) _

/-- The uniform bound (1 + 1/M)^k ≤ e < 3 for k ≤ M. -/
theorem ratio_bound (hM : 0 < M) {k : ℕ} (hk : k ≤ M) :
    (1 + (M : ℝ)⁻¹)^k ≤ exp 1 := by
  calc
    _ ≤ exp ((M : ℝ)⁻¹)^k := pow_le_pow_left₀ (by positivity)
      (by rw [add_comm]; exact add_one_le_exp _) k
    _ ≤ exp 1 := by
      rw [← exp_nat_mul, exp_le_exp, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast hk

private theorem cost_bound (hM : 0 < M) (x : ℕ) {k : ℕ} (hk : k ≤ M) :
    (x + x * M - 1)^k ≤ 3 * (x * M)^k := by
  have he : (x : ℝ) + x * M = x * M * (1 + (M : ℝ)⁻¹) := by
    have : (M : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have h' : ((x : ℝ) + x * M)^k ≤ 3 * (x * (M : ℝ))^k := by
    rw [he, mul_pow, mul_comm _ ((1 + (M : ℝ)⁻¹)^k)]
    exact mul_le_mul_of_nonneg_right ((ratio_bound hM hk).trans exp_one_lt_three.le) (by positivity)
  exact (Nat.pow_le_pow_left (Nat.sub_le _ _) k).trans (by exact_mod_cast h')

theorem input_bounds (hM : 1 < M) (hu : 0 < u) (hk : κ M u h ≤ M) :
    V M u (u+1) h ≤ R M u (u+1) h ∧ R M u (u+1) h ≤ 3 * V M u (u+1) h := by
  refine ⟨(legs_le hM hu _ _).2, ?_⟩
  unfold R V B
  rw [pow_succ]
  exact cost_bound (by omega) _ hk

theorem output_bounds (hM : 1 < M) (hu : 0 < u) (hh : 0 < h) (hk : κ M u h ≤ M) :
    h ≤ R M u (u-1) h ∧ R M u (u-1) h ≤ 3 * (B M u * h) := by
  refine ⟨(legs_le hM hu _ _).1, le_trans ?_ (Nat.mul_le_mul_left 3 (box_bounds hM hu hh).2)⟩
  have he : B M u = M^(u-1) * M := by rw [← pow_succ, Nat.sub_add_cancel hu, B]
  rw [R, he, add_comm]
  exact cost_bound (by omega) _ hk

/-- Exact logarithmic error from rounding the number of digit positions. -/
theorem log_V (hM : 1 < M) (hu : 0 < u) (hh : 0 < h) (t : ℕ) :
    (t : ℝ) / u * log h ≤ log (V M u t h) ∧
    log (V M u t h) ≤ (t : ℝ) / u * log h + t * log M := by
  obtain ⟨hl, hh'⟩ := box_bounds hM hu hh
  have hb : 0 < B M u := (Nat.zero_lt_one.trans (base_gt hM hu))
  have hx : 0 < (B M u : ℝ) := by exact_mod_cast hb
  have hm : 0 < (h : ℝ) := by exact_mod_cast hh
  have lo := Real.log_le_log hm (Nat.cast_le.mpr hl)
  have hpow : 0 < ((B M u ^ κ M u h : ℕ) : ℝ) := by positivity
  have hi := Real.log_le_log hpow (Nat.cast_le.mpr hh')
  rw [Nat.cast_mul, Real.log_mul hx.ne' hm.ne'] at hi
  have hu' : (u : ℝ) ≠ 0 := by positivity
  have ht : 0 ≤ (t : ℝ) / u := by positivity
  have he : log (V M u t h) =
      (t : ℝ) / u * log ((B M u ^ κ M u h : ℕ) : ℝ) := by
    simp only [V, B, Nat.cast_pow, Real.log_pow]
    field_simp
  rw [he]
  refine ⟨mul_le_mul_of_nonneg_left lo ht, (mul_le_mul_of_nonneg_left hi ht).trans_eq ?_⟩
  rw [mul_add, add_comm, B, Nat.cast_pow, Real.log_pow]
  congr 1
  field_simp

end SparseCounting.Wide.Digits
