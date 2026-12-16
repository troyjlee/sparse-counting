import SparseCounting.WideTypeBaseLaw

/-!
# Logarithmic laws for the full symmetrized layer

A strictly positive limiting slope makes the two floor ratios positive
on every sufficiently large multiple of the common denominator. After
k iterations the side and width obey logarithmic laws with explicit
constants, independent of the auxiliary cyclotomic order.
-/

noncomputable section
open Real
namespace SparseCounting.Wide.Window.Tree

variable {s : Shape} (t : Tree s)

def roundError (u : ℕ) : ℝ := 2 * (t.error u : ℝ) + 1
def sideError (u k : ℕ) : ℝ := (t.error u : ℝ) + 1 + k * t.roundError u
def widthError (u k : ℕ) : ℝ := 0 + k * t.roundError u

theorem sideError_nonneg (u k : ℕ) : 0 ≤ t.sideError u k := by
  unfold sideError roundError
  positivity

variable {t} {M u : ℕ}

/-- Eventual validity of both integer division steps. -/
theorem eventually_admissible (hu : 0 < u) (hb : 0 < t.minRate u) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → t.denom ∣ M → t.Admissible M u := by
  obtain ⟨K, hK⟩ := Padding.sublinear (2 * (t.error u : ℝ)) hb
  refine ⟨max (max K t.arity) 2, fun M hM hd ↦ ?_⟩
  have g := t.valid_of_large hu hd (by omega) (by omega)
  have hk := hK M (by omega)
  have ha := mul_le_mul_of_nonneg_right
    (show t.minRate u ≤ t.sideRate u from min_le_left _ _) (Nat.cast_nonneg (α := ℝ) M)
  have hw := mul_le_mul_of_nonneg_right
    (show t.minRate u ≤ t.widthRate u from min_le_right _ _) (Nat.cast_nonneg (α := ℝ) M)
  have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) (t.error u))
    (log_nonneg (by simp : (1 : ℝ) ≤ M+1))
  refine ⟨g, ?_, ?_⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [← log_le_log_iff (by exact_mod_cast t.E_pos M) (by exact_mod_cast g.F_pos)]
    linarith only [hk, ha, he, (abs_le.mp g.side_bounds).1]
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [← log_le_log_iff (by exact_mod_cast t.I_pos M) (by exact_mod_cast g.J_pos)]
    linarith only [hk, hw, (abs_le.mp g.width_bounds).1]

namespace Admissible

variable (g : t.Admissible M u)
include g

theorem law_lam :
    Padding.Law (fun i ↦ t.lam i u) (t.sideRate u) (t.roundError u) M := by
  rw [Padding.Law, mul_comm (t.sideRate u), lam]
  refine (Round.log_floor_error (t.E_pos M) g.hE g.side_bounds).trans ?_
  have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) (t.error u))
    (log_nonneg (by simp : (1 : ℝ) ≤ M+1))
  unfold roundError
  linarith only [he, g.log_two]

theorem law_mu : Padding.Law (fun i ↦ t.mu i u) (t.minRate u) (t.roundError u) M := by
  have hi := Nat.div_pos g.hI (t.I_pos M)
  rw [Padding.Law, mu, Round.log_min g.lam_pos hi, minRate,
    mul_comm _ (M : ℝ), mul_min_of_nonneg _ _ (Nat.cast_nonneg M)]
  refine Round.min_errors ?_ ((Round.log_floor_error (t.I_pos M) g.hI g.width_bounds).trans ?_)
  · rw [mul_comm (M : ℝ)]
    exact g.law_lam
  · unfold roundError
    linarith only [g.log_two]

theorem law_side (k : ℕ) :
    Padding.Law (fun i ↦ t.side i u k) (t.baseRate + k * t.sideRate u)
      (t.sideError u k) M := by
  simpa only [side, sideError, mul_assoc] using
    g.law_HS.mul_pow g.law_lam (Nat.mul_pos g.H_pos (t.S_pos M)) g.lam_pos k

theorem law_width (k : ℕ) :
    Padding.Law (fun i ↦ t.width i u k) (t.iRate + k * t.minRate u)
      (t.widthError u k) M :=
  (law_I g.hd).mul_pow g.law_mu (t.I_pos M) g.mu_pos k

end Admissible
end SparseCounting.Wide.Window.Tree
