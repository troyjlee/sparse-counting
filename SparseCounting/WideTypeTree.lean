import SparseCounting.WideTypeDigits
import SparseCounting.WideWindowTree

/-!
# Integral frequencies on a weighted polynomial tree

The common denominator is fixed with the tree. Every positive multiple
provides integral node and edge counts. Child counts sum exactly to their
parent count. The labels of the separated copies are actual words of
these counts, with the corresponding factorial and entropy estimates.
-/

noncomputable section
open Finset Real
namespace SparseCounting.Wide.Window.Tree

def frequency (M : ℕ) (p : ℚ) : ℕ := M / p.den * p.num.toNat

theorem frequency_cast {M : ℕ} {p : ℚ} (hp : 0 < p) (hd : p.den ∣ M) :
    (frequency M p : ℝ) = M * (p : ℝ) := by
  have hf : (frequency M p : ℚ) = M * p := by
    rw [frequency, Nat.cast_mul, ← Int.cast_natCast (R := ℚ) p.num.toNat,
      Int.toNat_of_nonneg (Rat.num_nonneg.mpr hp.le), ← Rat.den_mul_eq_num,
      ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hd]
  exact_mod_cast hf

variable {s : Shape} (t : Tree s)

/-- A common denominator for all reaches, not necessarily minimal. -/
def denom :=
  ((∏ j : t.Node, (t.reach j).den) * ∏ j : t.Leaf, (t.leafReach j).den) *
    ∏ j : t.Edge, (t.edgeReach j).den

theorem denom_pos : 0 < t.denom := by
  unfold denom
  exact Nat.mul_pos (Nat.mul_pos (prod_pos fun _ _ ↦ Rat.den_pos _)
    (prod_pos fun _ _ ↦ Rat.den_pos _)) (prod_pos fun _ _ ↦ Rat.den_pos _)

def m (M : ℕ) (j : t.Node) := frequency M (t.reach j)
def leafM (M : ℕ) (j : t.Leaf) := frequency M (t.leafReach j)
def childM (M : ℕ) (j : t.Node) (i : (t.step j).Index) := frequency M (t.edgeReach ⟨j,i⟩)

abbrev Label (M : ℕ) (j : t.Node) := TypeCount.Word (t.m M j) (t.childM M j)
def h (M : ℕ) (j : t.Node) := Fintype.card (t.Label M j)

def axis (u : ℕ) (j : t.Node) := if (t.step j).shared = .Z then u-1 else u+1
def digits (M u : ℕ) (j : t.Node) := Digits.κ M u (t.h M j)
def volume (M u : ℕ) (j : t.Node) := Digits.V M u (t.axis u j) (t.h M j)
def grid (M u : ℕ) (j : t.Node) := Digits.R M u (t.axis u j) (t.h M j)

variable {t} {M : ℕ}

theorem m_cast (hd : t.denom ∣ M) (j : t.Node) : (t.m M j : ℝ) = M * (t.reach j : ℝ) := by
  apply frequency_cast (t.reach_pos j)
  exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_prod_of_mem (fun i ↦ (t.reach i).den) (mem_univ j)) _) _) hd

theorem leafM_cast (hd : t.denom ∣ M) (j : t.Leaf) :
    (t.leafM M j : ℝ) = M * (t.leafReach j : ℝ) := by
  apply frequency_cast (t.leafReach_pos j)
  exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (dvd_prod_of_mem (fun i ↦ (t.leafReach i).den) (mem_univ j)) _) _) hd

theorem childM_cast (hd : t.denom ∣ M) (j : t.Node) (i : (t.step j).Index) :
    (t.childM M j i : ℝ) = t.m M j * ((t.step j).prob i : ℝ) := by
  have he : (t.edgeReach ⟨j, i⟩).den ∣ M := dvd_trans (dvd_mul_of_dvd_right
    (dvd_prod_of_mem (fun a ↦ (t.edgeReach a).den) (mem_univ ⟨j,i⟩)) _) hd
  rw [childM, frequency_cast (t.edgeReach_pos _) he, m_cast hd, edgeReach, Rat.cast_mul, mul_assoc]

theorem childM_sum (hd : t.denom ∣ M) (j : t.Node) :
    ∑ i, t.childM M j i = t.m M j := by
  apply Nat.cast_injective (R := ℝ)
  simp only [Nat.cast_sum, childM_cast hd, ← mul_sum, Step.prob_sum_real, mul_one]

theorem h_pos (hd : t.denom ∣ M) (j : t.Node) : 0 < t.h M j :=
  TypeCount.word_pos (childM_sum hd j)

theorem h_card (hd : t.denom ∣ M) (j : t.Node) :
    t.h M j = Nat.multinomial univ (t.childM M j) := TypeCount.word_card (childM_sum hd j)

theorem log_h (hd : t.denom ∣ M) (j : t.Node) :
    t.m M j * (t.step j).entropy -
      Fintype.card (t.step j).Index * log ((t.m M j : ℝ) + 1) ≤ log (t.h M j) ∧
    log (t.h M j) ≤ t.m M j * (t.step j).entropy :=
  TypeCount.log_word_bounds (childM_sum hd j) (childM_cast hd j)

end SparseCounting.Wide.Window.Tree
