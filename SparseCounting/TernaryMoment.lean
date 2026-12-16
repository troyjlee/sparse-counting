import SparseCounting.FairMoment

/-!
# A symmetric integer encoding of the ternary Fourier phase

Use representatives 2, 3 and 4 for -1, 0 and 1 modulo three.
For every fixed row, the centered contribution is either zero or
uniform on {-1,0,1}. The moment bound holds row by row.
-/

noncomputable section
open Finset
namespace SparseCounting
abbrev Trit := Fin 3
abbrev Trits (r : ℕ) := Fin r → Trit

def tritExponent (x y : Trit) : ℕ :=
  if x = 0 ∨ y = 0 then 3 else if x = y then 4 else 2

theorem trit_bounds : ∀ x y, tritExponent x y ≤ 4 ∧
    tritExponent x y % 3 = (x.val*y.val) % 3 := by decide

def tritSum {r : ℕ} (x y : Trits r) : ℝ := ∑ i, ((tritExponent (x i) (y i) : ℝ) - 3)

theorem trit_moment (x : Trit) (t : ℝ) :
    ∑ y : Trit, Real.exp (t * ((tritExponent x y : ℝ) - 3)) ≤ 3 * Real.exp (t^2/2) := by
  have hl := Real.one_le_cosh t
  have hu := Real.cosh_le_exp_half_sq t
  rw [Real.cosh_eq] at hl hu
  rw [Fin.sum_univ_three]
  fin_cases x <;> norm_num [tritExponent] <;> linarith [sq_nonneg t]

theorem trit_sum_moment {r : ℕ} (x : Trits r) (t : ℝ) :
    avg (fun y ↦ Real.exp (t * tritSum x y)) ≤ Real.exp (r * (t^2/2)) := by
  let f (i : Fin r) (y : Trit) := Real.exp (t * ((tritExponent (x i) y : ℝ) - 3))
  rw [avg, div_le_iff₀ (by positivity)]
  simp_rw [tritSum,mul_sum,Real.exp_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Fin r ↦ Trit) f]
  calc
    _ ≤ ∏ _i : Fin r, 3 * Real.exp (t^2/2) :=
      prod_le_prod₀ (fun _ _ ↦ sum_nonneg (fun _ _ ↦ (Real.exp_pos _).le))
        (fun i _ ↦ trit_moment (x i) t)
    _ = _ := by
      simp [Trits,Trit,mul_pow,Real.exp_nat_mul,mul_comm]

end SparseCounting
