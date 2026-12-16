import SparseCounting.WideTypeSlopes
import SparseCounting.WideWindowSlopes

/-!
# Integer rounding in the symmetrized dimensions
-/

noncomputable section
open Real
namespace SparseCounting.Wide.Window.Round

/-- Rounded-up integer ratio. Only positive denominators are used. -/
def up (x y : ℕ) := (x+y-1)/y

variable {x y z : ℕ}

theorem up_le (hy : 0 < y) : up x y ≤ z ↔ x ≤ y*z := by
  rw [up, Nat.div_le_iff_le_mul hy, mul_comm y z]
  omega

theorem le_mul_up (x : ℕ) (hy : 0 < y) : x ≤ y * up x y :=
  (up_le hy).mp le_rfl

theorem mul_up_le (x y : ℕ) : y * up x y ≤ x + y :=
  (Nat.mul_div_le _ _).trans (Nat.sub_le _ _)

theorem mul_up_max (hx : 0 < x) (hy : 0 < y) :
    max x y ≤ y * up x y ∧ y * up x y ≤ 2 * max x y := by
  have h := le_mul_up x hy
  have hu : 0 < up x y := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero] at h
    omega
  exact ⟨max_le h (Nat.le_mul_of_pos_right y hu),
    (mul_up_le x y).trans (by omega)⟩

theorem div_bounds (hy : 0 < y) (h : y ≤ x) :
    y * (x/y) ≤ x ∧ x ≤ 2 * (y * (x/y)) := by
  have h' := Nat.le_mul_of_pos_right y (Nat.div_pos h hy)
  have hx := Nat.lt_mul_div_succ x hy
  rw [mul_add, mul_one] at hx
  exact ⟨Nat.mul_div_le _ _, by omega⟩

theorem log_div_bounds (hy : 0 < y) (h : y ≤ x) :
    log x - log y - log 2 ≤ log ((x/y : ℕ) : ℝ) ∧
    log ((x/y : ℕ) : ℝ) ≤ log x - log y := by
  obtain ⟨hl, hu⟩ := div_bounds hy h
  have hp : (0 : ℝ) < ((x/y : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos h hy
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hx' : (0 : ℝ) < x := by exact_mod_cast hy.trans_le h
  have hl' := log_le_log (mul_pos hy' hp) (by exact_mod_cast hl :
    (y : ℝ) * (↑(x/y : ℕ) : ℝ) ≤ x)
  have hu' := log_le_log hx' (by exact_mod_cast hu :
    (x : ℝ) ≤ 2 * (y * (↑(x/y : ℕ) : ℝ)))
  rw [log_mul hy'.ne' hp.ne'] at hl'
  rw [log_mul (by positivity) (mul_pos hy' hp).ne', log_mul hy'.ne' hp.ne'] at hu'
  constructor <;> linarith

theorem log_min (hx : 0 < x) (hy : 0 < y) :
    log ((min x y : ℕ) : ℝ) = min (log x) (log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (log_le_log (by exact_mod_cast hx) (Nat.cast_le.mpr h))]
  · rw [min_eq_right h, min_eq_right (log_le_log (by exact_mod_cast hy) (Nat.cast_le.mpr h))]

theorem log_max (hx : 0 < x) (hy : 0 < y) :
    log ((max x y : ℕ) : ℝ) = max (log x) (log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (log_le_log (by exact_mod_cast hx) (Nat.cast_le.mpr h))]
  · rw [max_eq_left h, max_eq_left (log_le_log (by exact_mod_cast hy) (Nat.cast_le.mpr h))]

theorem log_up_error (hx : 0 < x) (hy : 0 < y) :
    |log ((y * up x y : ℕ) : ℝ) - max (log x) (log y)| ≤ log 2 := by
  obtain ⟨hl, hu⟩ := mul_up_max hx hy
  have h : 0 < max x y := hx.trans_le (le_max_left _ _)
  have h₁ := log_le_log (by exact_mod_cast h) (Nat.cast_le.mpr hl)
  have h₂ := log_le_log (by exact_mod_cast h.trans_le hl) (Nat.cast_le.mpr hu)
  rw [Nat.cast_mul 2, log_mul (by positivity) (by positivity)] at h₂
  rw [← log_max hx hy, abs_of_nonneg (sub_nonneg.mpr h₁), sub_le_iff_le_add]
  exact_mod_cast h₂

theorem min_errors {a b c d e : ℝ} (h₁ : |a-c| ≤ e) (h₂ : |b-d| ≤ e) :
    |min a b - min c d| ≤ e := by
  obtain ⟨h₁, h₃⟩ := abs_le.mp h₁
  obtain ⟨h₂, h₄⟩ := abs_le.mp h₂
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [le_sub_iff_add_le, add_comm, ← sub_eq_add_neg, ← min_sub_sub_right]
    exact min_le_min (by linarith) (by linarith)
  · rw [sub_le_iff_le_add, add_comm, ← min_add_add_right]
    exact min_le_min (by linarith) (by linarith)

theorem log_floor_error {a e : ℝ} (hy : 0 < y) (h : y ≤ x)
    (he : |log x - log y - a| ≤ e) :
    |log ((x/y : ℕ) : ℝ) - a| ≤ e + log 2 := by
  obtain ⟨h₁, h₂⟩ := log_div_bounds hy h
  obtain ⟨h₃, h₄⟩ := abs_le.mp he
  have h₅ : 0 ≤ log 2 := log_nonneg (by norm_num)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SparseCounting.Wide.Window.Round
