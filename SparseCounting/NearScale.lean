import SparseCounting.NearBatch
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Choosing the width of the short products

The exponent constant comes from the expansion program. The saving
is absolute and can be very small. All inequalities hold at finite N.
-/

noncomputable section
namespace SparseCounting.Nearest
open Expansion

def precision (g : ℕ) := Nat.clog 2 (100*g)

def program (d g : ℕ) := build 2 (by decide : 128 ≤ 4096) d (precision g)

def ceiling (d g : ℕ) := 2 ^ exponent 2 4096 d (precision g)

def factor := (Nat.log 2 4096 + 4101) * (4096 + 2 * localDegree 2) * 32

def saving : ℝ := 1 / (18 * (32 * (factor : ℝ))^2)

theorem saving_bounds : 0 < saving ∧ saving ≤ 1/4 := by
  have hf : 0 < factor := by unfold factor; positivity
  have hu : (1:ℝ) ≤ factor := by exact_mod_cast hf
  unfold saving
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) ?_⟩
  nlinarith [one_le_pow₀ hu (n := 2)]

variable {N g d : ℕ} {c : ℝ}

theorem precision_bounds (hg : 1 < g) :
    1 ≤ precision g ∧ (precision g : ℝ) ≤ 9 * Real.logb 2 g := by
  have hp : 1 < 100*g := by omega
  refine ⟨Nat.clog_pos (by decide) hp, ?_⟩
  have h1 : 1 ≤ Real.logb 2 g :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr (by
      rw [Real.rpow_one]; exact_mod_cast hg)
  have he : (2:ℝ)^precision g ≤ 2^8 * g := by
    exact_mod_cast (root_padding hp).le.trans (by ring_nf; omega : 2*(100*g) ≤ 2^8*g)
  have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) he
  rw [Real.logb_mul (by norm_num) (by positivity), ← Real.rpow_natCast,
    Real.logb_rpow (by norm_num) (by norm_num), ← Real.rpow_natCast,
    Real.logb_rpow (by norm_num) (by norm_num)] at hl
  push_cast at hl
  linarith

theorem dimensions (hn : 2 ≤ N) (hc : 1 ≤ c) (hd : d = ⌈c * Real.logb 2 N⌉₊) :
    0 < d ∧ N ≤ 2^d ∧ (d : ℝ) ≤ 2*c*Real.logb 2 N := by
  have hl : 1 ≤ Real.logb 2 N :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr (by
      rw [Real.rpow_one]; exact_mod_cast hn)
  have h1 := one_le_mul_of_one_le_of_one_le hc hl
  subst d
  refine ⟨Nat.ceil_pos.mpr (by linarith), ?_, ?_⟩
  · have ht := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
      (by positivity : (0:ℝ) < N)).mp
      ((le_mul_of_one_le_left (by linarith : 0 ≤ Real.logb 2 N) hc).trans (Nat.le_ceil _))
    rw [Real.rpow_natCast] at ht
    exact_mod_cast ht
  · linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ c * Real.logb 2 N)]

theorem scale_ineq {a b L D : ℝ} (hc : 1 ≤ c) (hl : 1 ≤ L) (ha : 0 ≤ a)
    (hd : D ≤ 2*c*L) (hA : a ≤ 9*(saving/c*L)) (hs : b^2 ≤ D*a) :
    32 * ((factor : ℝ) * b) ≤ L := by
  have hf : 0 < factor := by unfold factor; positivity
  have hc' : 0 < c := by linarith
  have hl' : 0 < L := by linarith
  have hi : (32 * ((factor:ℝ) * b))^2 ≤ L^2 := by
    rw [← mul_assoc, mul_pow]
    refine (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul hd hA ha (by positivity)))
      (sq_nonneg _)).trans_eq ?_
    unfold saving
    field_simp
    ring
  exact le_of_sq_le_sq hi hl'.le

theorem ceiling_small (hn : 2 ≤ N) (hc : 1 ≤ c) (hd : d = ⌈c * Real.logb 2 N⌉₊)
    (hg : 1 < g) (hu : (g:ℝ) ≤ (N:ℝ)^(saving/c)) : ceiling d g ^ 32 ≤ N := by
  have hl : 1 ≤ Real.logb 2 N :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr (by
      rw [Real.rpow_one]; exact_mod_cast hn)
  have hx := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hu
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at hx
  have ha := (precision_bounds hg).2.trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  let b := Nat.sqrt (d*precision g)
  have he : (b:ℝ)^2 ≤ (d:ℝ)*precision g := by
    rw [sq]; exact_mod_cast Nat.sqrt_le (d*precision g)
  have hi := scale_ineq hc hl (by positivity) (dimensions hn hc hd).2.2 ha he
  have eq : exponent 2 4096 d (precision g) = factor * b := by
    unfold exponent degree factor b
    ring
  rw [ceiling, eq, ← pow_mul, Nat.mul_comm _ 32]
  have hu' := (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2)
    (by positivity : (0:ℝ) < N)).mp
    (show ((↑(32 * (factor*b) : ℕ)) : ℝ) ≤ Real.logb 2 N by push_cast; exact hi)
  rw [Real.rpow_natCast] at hu'
  exact_mod_cast hu'

end SparseCounting.Nearest
