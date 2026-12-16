import SparseCounting.ModSampling
import SparseCounting.LemmaFive
import SparseCounting.Radii

/-!
# Simultaneous intervals for the side slots

The main slot pays q - 1. Every other slot pays at most twice its
radius times p, including zero cost for singleton windows.
-/

noncomputable section
open Finset
namespace SparseCounting

namespace Plan

def modRadius (t : Plan) (k n m A : ℕ) (j : t.Slot) : ℝ :=
  16 * t.sigma k j * (Real.sqrt (A + (t.label k j : ℝ)) + Real.sqrt (n * (A : ℝ) / m))

theorem modRadius_nonneg (t : Plan) (k n m A : ℕ) (j : t.Slot) :
    0 ≤ t.modRadius k n m A j := by
  have h := t.sigma_nonneg k j
  unfold modRadius
  positivity

open scoped Classical in
def modReads (t : Plan) (p e : ℕ) (ρ : t.Slot → ℝ) (j : t.Slot) : ℕ :=
  if j = t.mainSlot then e else reads p (ρ j)

theorem modReads_main (t : Plan) (p e : ℕ) (ρ : t.Slot → ℝ) :
    t.modReads p e ρ t.mainSlot = e := by simp [modReads]

theorem modReads_side (t : Plan) (p e : ℕ) (ρ : t.Slot → ℝ) (j : t.Slot)
    (hj : j ≠ t.mainSlot) : t.modReads p e ρ j = reads p (ρ j) := by
  simp [modReads, hj]

open scoped Classical in
theorem modReads_cost (t : Plan) {p : ℕ} (hp : 2 ≤ p) (e : ℕ)
    (ρ : t.Slot → ℝ) (hρ : ∀ j, 0 ≤ ρ j) :
    (Layout.readCost p (t.modReads p e ρ) : ℝ) ≤
      (p : ℝ)^e + 2 * p * ∑ j ∈ univ.erase t.mainSlot, ρ j := by
  classical
  unfold Layout.readCost
  rw [← add_sum_erase _ _ (mem_univ t.mainSlot), modReads_main, Nat.cast_add,
    Nat.cast_sum, mul_sum]
  apply add_le_add
  · exact_mod_cast Nat.sub_le (p^e) 1
  apply sum_le_sum
  intro j hj
  rw [modReads_side _ _ _ _ _ (mem_erase.mp hj).1]
  calc
    _ ≤ (p : ℝ) * ⌊2 * ρ j⌋₊ := by exact_mod_cast reads_cost hp (ρ j)
    _ ≤ (p : ℝ) * (2 * ρ j) := mul_le_mul_of_nonneg_left
      (Nat.floor_le (mul_nonneg (by norm_num) (hρ j))) (Nat.cast_nonneg _)
    _ = _ := by ring

end Plan

namespace Layout
variable {n m p T W k d A : ℕ} [hp : Fact p.Prime] [NeZero n] [NeZero m]

/-- Lemma 5 supplies the outer event simultaneously for every slot.
The accuracy of the inner count uses the other half of the error budget. -/
theorem covered_mod (hT : 2 ≤ T) (hW : W ≤ T) (hn : n ≤ 2^k) (hu : 2^k ≤ 2*n)
    (hk : 4 ≤ k) (ht : T < 2^k) (ha : 1 ≤ A) (e : ℕ)
    (hP : Predicts p W m (2 * 2^A) d) :
    let t := (dyadic p T k).plan
    PredictsMod p T n (p^e) (2^A) (d + readCost p (t.modReads p e (t.modRadius k n m A))) := by
  classical
  let L := dyadic p T k
  let ρ := L.plan.modRadius k n m A
  let a (w : Fin (m+1)) (j : L.plan.Slot) := ⌈L.sampleCenter hn w j - ρ j⌉₊
  let Ω := Equiv.Perm (Fin n) × (Fin m → Fin n)
  refine mod_sample (Ω := Ω) hT hW hn Prod.fst Prod.snd a _ (L.plan.modReads_main p e ρ) ?_ hP
  intro z
  apply (chance_spec _ _).mp
  have hc := lemma_five (p := p) (m := m) hn hu hk ht z
    (by exact_mod_cast ha : (1 : ℝ) ≤ A) (le_refl 16)
  rw [Real.rpow_natCast] at hc
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_left (chance_mono ?_) (by positivity)) hc
  intro i hi hall
  apply hi
  intro j hj
  rw [Plan.modReads_side _ _ _ _ _ hj]
  exact reads_cover hp.out.two_le (hall j)

end Layout
end SparseCounting
