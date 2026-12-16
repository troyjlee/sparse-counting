import SpectralCounting.Wires
import OAI.LinearAlgebra.FiniteFourier.CopySwap

/-!
# A joint multiplier at any auxiliary site

We copy the two labels there in succession. Reading the second label
through the first copy is valid on the entire support. Evaluating a
linear functional on the two auxiliary labels multiplies the coefficient
by the prescribed scalar. No invertibility of that scalar is needed.
-/

noncomputable section
open scoped Classical
open Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
open SparseCounting SparseCounting.Fourier

namespace SpectralCounting
variable {K : Type} [Field K] {A B : Type}
  [Fintype A] [Fintype B]

private theorem matching (w : A × A → K) (z : ∀ i, (swapRaw w).Leg i)
    (h : (swapRaw w).coeff z ≠ 0) : (z 0 : A) = z 3 ∧ (z 1 : A) = z 2 := by
  by_contra hn
  exact h (ite_eq_right hn)

private theorem first_support (w : A × A → K) (t : ∀ i, (firstSwapCopy w).Leg i)
    (ht : (firstSwapCopy w).coeff t ≠ 0) :
    (swapRaw w).coeff (fun i ↦ (t (some i)).1 ⟨i,rfl⟩) ≠ 0 := by
  intro hn
  apply ht
  change @ite K _ (Classical.propDecidable _)
    ((swapRaw w).coeff (fun i ↦ (t (some i)).1 ⟨i,rfl⟩)) 0 = 0
  rw [hn, ite_self]

def detour (a b z : Plane) : ℝ := (dist a z + dist b z - dist a b)/2

theorem copy_pair (P : Prices K) [Nonempty A] (w : A × A → K) (a b c d z : Plane) :
    P.price (copiedSwapRaw w) (fun i ↦ i.elim z (![a,b,d,c] : Fin 4 → Plane)) ≤
      P.price (swapRaw w) ![a,b,d,c] +
        (detour a c z + detour b d z) * Real.logb 2 (Fintype.card A) := by
  let y (i : Option (Fin 4)) := i.elim z (![a,b,d,c] : Fin 4 → Plane)
  let e := Fintype.equivFin A
  have copy : PlaneCopying P := planeCopying_of_spectralPrices P
  have h₁ : P.price (firstSwapCopy w) y ≤ P.price ((swapRaw w).group some) y +
      detour c a z * Real.logb 2 (Fintype.card A) := by
    apply copy ((swapRaw w).group some) y ![some 3, some 0, none] Fintype.card_pos
      (thirdSwapLabel w) (fun b ↦ e (b ⟨0,rfl⟩))
    intro t ht
    exact congrArg e (matching w (fun i ↦ t (some i) ⟨i,rfl⟩) ht).1.symm
  have h₂ : P.price (secondSwapCopy w) y ≤ P.price (firstSwapCopy w) y +
      detour d b z * Real.logb 2 (Fintype.card A) := by
    apply copy (firstSwapCopy w) y ![some 2, some 1, none] Fintype.card_pos
      (secondSwapLabel w) (fun b ↦ e (b.1 ⟨1,rfl⟩))
    intro t ht
    exact congrArg e (matching w _ (first_support w t ht)).2.symm
  have h := h₂.trans (add_le_add_left h₁ _)
  rw [← P.group, placed_price_class_eq P y (ofRaw_eq_iff.mpr (secondSwapCopy_equivalent w))] at h
  refine h.trans_eq ?_
  change P.price (swapRaw w) ![a,b,d,c] + _ + _ = _
  unfold detour
  rw [dist_comm c a, dist_comm d b]
  ring

theorem multiply_copied (w f : A × A → K) :
    ((swapRaw (fun j ↦ w j * f j)).group some).Restricts (copiedSwapRaw w) := by
  apply centralLabel_contracts _ (A × A) f
  intro t
  have result (i j k l : A) :
      weightedSwapEntry (fun v ↦ w v * f v) i j k l =
      ∑ u : A × A, (@ite K (u = (k,l)) (Classical.propDecidable _) (weightedSwapEntry w i j k l) 0) * f u := by
    simp [weightedSwapEntry, ite_mul]
  exact result (t 0) (t 1) (t 2) (t 3)

theorem multiplier (P : Prices K) [Nonempty A] (e : B ≃ A) (T D : Matrix A B K)
    (a b c d z : Fourier.Plane.Point) :
    cost P (phase (entryMul T D)) a b c d ≤ cost P (phase T) a b c d +
      (Fourier.Plane.excess a c z + Fourier.Plane.excess b d z) * Real.logb 2 (Fintype.card A) := by
  unfold cost
  rw [phase_as_swap P e, phase_as_swap P e]
  let y (i : Option (Fin 4)) := i.elim (site z) (![site a,site b,site d,site c] : Fin 4 → Plane)
  have h := placed_price_mono P y (multiply_copied (weight e T) (weight e D))
  rw [← P.group] at h
  have h' := copy_pair P (weight e T) (site a) (site b) (site c) (site d) (site z)
  simp only [detour, site_dist] at h'
  exact h.trans h'

end SpectralCounting
