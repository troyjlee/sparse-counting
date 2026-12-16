import SparseCounting.WideWindowConstruction
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# Choosing the separator exponent and the number of layers

A fixed strict gap in the slopes absorbs every logarithmic error term.
-/

noncomputable section
open Real
namespace SparseCounting.Wide.Window.Padding

variable {a b c d α : ℝ}

/-- Choice of the integral separator exponent u. -/
theorem choose_u {r hin hout σ : ℝ} (hr : 0 < r) (hi : 0 ≤ hin)
    (ha : α < 1) (hs : α*r < 2*σ) :
    ∃ u : ℕ, 2 ≤ u ∧ 0 < r+hin/u ∧
      α * (r+hin/u) < min (r+hin/u) (2*(σ-hout/u)) := by
  have hgap : 0 < 2*σ-α*r := sub_pos.mpr hs
  obtain ⟨k,hk⟩ := exists_nat_gt ((α*hin+2*hout)/(2*σ-α*r))
  let u := k + 2
  have hu : (0:ℝ) < u := by unfold u; positivity
  have hg := (div_lt_iff₀ hgap).mp
    (hk.trans_le (Nat.cast_le.mpr (show k ≤ u by omega)))
  have hpos : 0 < r+hin/u := by positivity
  refine ⟨u,by omega,hpos,lt_min ?_ ?_⟩
  · exact mul_lt_of_lt_one_left hpos ha
  · field_simp
    linarith

/-- The sign of the base slopes c and d is immaterial. -/
theorem choose_k (ha : 0 < a) (h : α*a < b) (c d : ℝ) :
    ∃ k : ℕ, 0 < k ∧ 0 < c+k*a ∧ α*(c+k*a) < d+k*b := by
  have hg : 0 < b-α*a := sub_pos.mpr h
  obtain ⟨m,hm⟩ := exists_nat_gt (max (-c/a) ((α*c-d)/(b-α*a)))
  let k := m + 1
  have hk := hm.trans_le (Nat.cast_le.mpr (show m ≤ k by omega))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hk
  exact ⟨k,by omega,by linarith [(div_lt_iff₀ ha).mp h1],
    by linarith [(div_lt_iff₀ hg).mp h2]⟩

/-- The accumulated error coefficient in a product with a fixed power. -/
def Law (N : ℕ → ℕ) (a b : ℝ) (j : ℕ) :=
  |log (N j) - a*j| ≤ b * log ((j:ℝ)+1)

variable {N W : ℕ → ℕ} {j : ℕ}

theorem Law.mul_pow (hn : Law N a b j) (hw : Law W c d j)
    (hp : 0 < N j) (hq : 0 < W j) (k : ℕ) :
    Law (fun i => N i * W i ^ k) (a+k*c) (b+k*d) j := by
  unfold Law at *
  push_cast
  rw [log_mul (by positivity) (by positivity),log_pow,
    show log (N j) + k*log (W j) - (a+k*c)*j =
      (log (N j)-a*j) + k*(log (W j)-c*j) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ k by positivity)]
  exact (add_le_add hn (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg k))).trans_eq (by ring)

/-- Elementary eventual sublinearity, with arbitrary fixed coefficient. -/
theorem sublinear (b : ℝ) (hd : 0 < d) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → b * log ((j:ℝ)+1) < d*j := by
  by_cases hb : 0 < b
  · let δ := d/(2*b)
    have hδ : 0 < δ := by unfold δ; positivity
    have he : b * δ = d/2 := by unfold δ; field_simp
    obtain ⟨J,hJ⟩ := exists_nat_gt (2*b*(δ-1-log δ)/d)
    refine ⟨J,fun j hj => ?_⟩
    have hg := (div_lt_iff₀ hd).mp (hJ.trans_le (Nat.cast_le.mpr hj))
    have hlog := log_le_sub_one_of_pos (show 0 < ((j:ℝ)+1)*δ by positivity)
    rw [log_mul (by positivity) (by positivity)] at hlog
    linarith [mul_le_mul_of_nonneg_left hlog hb.le,
      congrArg (fun x : ℝ => x*j) he]
  · refine ⟨1,fun j hj => ?_⟩
    have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hb) (log_nonneg (by simp))).trans_lt
      (mul_pos hd hj')

theorem regular (ha : 0 < a) (hα : 0 ≤ α) (hc : α*a < c) (b d : ℝ) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → Law N a b j → Law W c d j →
      0 < N j ∧ 0 < W j ∧ (a/2)*j < log (N j) ∧ α*log (N j) < log (W j) := by
  obtain ⟨I,hI⟩ := sublinear b (show 0 < a/2 by positivity)
  obtain ⟨J,hJ⟩ := sublinear (α*b+d) (sub_pos.mpr hc)
  refine ⟨max I J, fun j hj hn hw => ?_⟩
  obtain ⟨hi,hj⟩ := max_le_iff.mp hj
  have h1 := (abs_le.mp hn).1
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hn).2 hα
  have h3 := (abs_le.mp hw).1
  have hl : (a/2)*j < log (N j) := by linarith [hI j hi]
  have hm : α*log (N j) < log (W j) := by linarith [hJ j hj]
  have hp : 0 < log (N j) := lt_of_le_of_lt (by positivity) hl
  have hq : 0 < log (W j) := lt_of_le_of_lt (by positivity) hm
  exact ⟨Nat.pos_of_ne_zero (fun h => by simp [h] at hp),
    Nat.pos_of_ne_zero (fun h => by simp [h] at hq),hl,hm⟩

end SparseCounting.Wide.Window.Padding
