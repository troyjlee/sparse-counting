import SparseCounting.Labels
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The scales in equation (4)

The indexing agrees with `Plan.encode`. A high split retains the child
scale and pays for a bounded remainder. A low split starts a new scale.
-/

noncomputable section
open Finset

namespace SparseCounting

/-- Square root of the number of positions, including padding. -/
def rootSize (k : ℕ) : ℝ := Real.sqrt (2 ^ k)

theorem rootSize_pos (k : ℕ) : 0 < rootSize k := by
  unfold rootSize
  positivity

theorem rootSize_split (k : ℕ) :
    Real.sqrt (blocks k : ℝ) * rootSize (half k) = rootSize k := by
  unfold rootSize
  rw [← Real.sqrt_mul (by positivity)]
  have h : (blocks k : ℝ) * 2 ^ half k = 2 ^ k := by exact_mod_cast blocks_mul k
  rw [h]

namespace Plan

def mainSlot : (t : Plan) → t.Slot
  | .leaf => ()
  | .node _ _ _ t => (false, t.mainSlot)

def sigma : (t : Plan) → ℕ → t.Slot → ℝ
  | .leaf, k, _ => rootSize k
  | .node K M _ t, k, (false, j) => Real.sqrt K * (t.sigma (half k) j + M)
  | .node K M _ _, _, (true, _) => Real.sqrt K * (M : ℝ) ^ 2

theorem sigma_nonneg (t : Plan) (k : ℕ) (j : t.Slot) : 0 ≤ t.sigma k j := by
  induction t generalizing k with
  | leaf => exact (rootSize_pos k).le
  | node K M hM t ih =>
    obtain ⟨b, j⟩ := j
    cases b with
    | false =>
      exact mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (ih (half k) j) (Nat.cast_nonneg _))
    | true => exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)

theorem label_main (t : Plan) (k : ℕ) : t.label k t.mainSlot = 0 := by
  induction t generalizing k with
  | leaf => rfl
  | node _ _ _ _ ih => exact ih (half k)

theorem label_le (t : Plan) (k : ℕ) (j : t.Slot) : t.label k j ≤ k := by
  induction t generalizing k with
  | leaf => exact Nat.zero_le _
  | node K M hM t ih =>
    obtain ⟨b, j⟩ := j
    cases b with
    | false => exact (ih (half k) j).trans (by unfold half; omega)
    | true => exact le_rfl

def labelWeight (t : Plan) (k : ℕ) (j : t.Slot) : ℝ :=
  Real.sqrt (1 + (t.label k j : ℝ))

theorem labelWeight_le (t : Plan) (k : ℕ) (j : t.Slot) :
    t.labelWeight k j ≤ k + (1 : ℝ) := by
  have h : (t.label k j : ℝ) ≤ k := by exact_mod_cast t.label_le k j
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [sq_nonneg (k : ℝ)]⟩

def mass (t : Plan) (k : ℕ) : ℝ :=
  ∑ j, t.sigma k j * t.labelWeight k j

open scoped Classical in
def sideMass (t : Plan) (k : ℕ) : ℝ :=
  ∑ j ∈ univ.erase t.mainSlot, t.sigma k j * t.labelWeight k j

theorem sideMass_nonneg (t : Plan) (k : ℕ) : 0 ≤ t.sideMass k := by
  classical
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (t.sigma_nonneg k j) (Real.sqrt_nonneg _)

theorem mass_eq (t : Plan) (k : ℕ) :
    t.mass k = t.sigma k t.mainSlot + t.sideMass k := by
  classical
  unfold mass sideMass
  rw [← Finset.add_sum_erase _ _ (mem_univ t.mainSlot)]
  simp [labelWeight, label_main]

/-- The inherited part of the mass picks up only the factor √K. Every
child slot incurs one high remainder cost and one new low cost. -/
theorem node_mass (t : Plan) (k K M : ℕ) (hM : 0 < M) :
    (node K M hM t).mass k ≤ Real.sqrt K *
      (t.mass (half k) + Fintype.card t.Slot * ((M : ℝ) + (M : ℝ)^2) * (k + 1)) := by
  let A := node K M hM t
  let f (b : Bool) (j : t.Slot) := A.sigma k (b, j) * A.labelWeight k (b, j)
  change (∑ j : Bool × t.Slot, f j.1 j.2) ≤ _
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  have hc : (Fintype.card t.Slot : ℝ) * ((M : ℝ) + (M : ℝ)^2) * (k + 1) =
      ∑ _j : t.Slot, ((M : ℝ) + (M : ℝ)^2) * (k + 1) := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
  rw [hc, mass, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let L := A.labelWeight k (true, j)
  let H := t.labelWeight (half k) j
  have hl : L ≤ (k : ℝ) + 1 := A.labelWeight_le k (true, j)
  have hh : H ≤ (k : ℝ) + 1 := A.labelWeight_le k (false, j)
  change Real.sqrt K * (M : ℝ)^2 * L + Real.sqrt K * (t.sigma (half k) j + M) * H ≤ _
  calc
    _ = Real.sqrt K * (t.sigma (half k) j * H + ((M : ℝ) * H + (M : ℝ)^2 * L)) := by ring
    _ ≤ Real.sqrt K * (t.sigma (half k) j * H +
        ((M : ℝ) * (k + 1) + (M : ℝ)^2 * (k + 1))) := by gcongr
    _ = _ := by rw [← add_mul]

end Plan
end SparseCounting
