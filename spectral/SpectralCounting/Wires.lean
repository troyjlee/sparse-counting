import SpectralCounting.Gates
import OAI.LinearAlgebra.FiniteFourier.SwapWeights

/-!
# Reordering the outputs and charging the two wires

The two registers may be indexed by different types. We identify their
bases only when evaluating the upstream swap, using any bijection.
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

private def flipOut : Equiv.Perm (Fin 4) := Equiv.swap 2 3

private def singleFiber (T : Raw.{0} (Fin 4) K) (i j : Fin 4) (h : flipOut i = j) :
    T.Leg i ≃ (T.group flipOut).Leg j where
  toFun v b := (show i = b.val from flipOut.injective (h.trans b.property.symm)) ▸ v
  invFun z := z ⟨i,h⟩
  left_inv _ := rfl
  right_inv z := by
    funext b
    obtain ⟨k,hk⟩ := b
    obtain rfl := flipOut.injective (h.trans hk.symm)
    rfl

theorem reorder_price (P : Prices K) (T : Matrix A B K) (a b c d : Plane) :
    P.price (raw (swap T)) ![a,b,d,c] = P.price (raw (phase T)) ![a,b,c,d] := by
  let U := raw (phase T)
  let x := ![a,b,d,c]
  have hx : x ∘ flipOut = ![a,b,c,d] := by funext i; fin_cases i <;> rfl
  have he : ofRaw (raw (swap T)) = ofRaw (U.group flipOut) := by
    let e := four (F := fun j ↦ (raw (swap T)).Leg j ≃ (U.group flipOut).Leg j)
      (singleFiber U 0 0 rfl) (singleFiber U 1 1 rfl)
      (singleFiber U 3 2 rfl) (singleFiber U 2 3 rfl)
    refine ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
    intro z
    change swap T (z 0,z 1) (z 2,z 3) = phase T (z 0,z 1) (z 3,z 2)
    simp [swap, phase, diagonal_apply, Prod.ext_iff]
  exact (placed_price_class_eq P x he).trans ((P.group U flipOut x).symm.trans (by rw [hx]))

def weight (e : B ≃ A) (T : Matrix A B K) (z : A × A) := T z.2 (e.symm z.1)

theorem swap_price (P : Prices K) (e : B ≃ A) (T : Matrix A B K) (x : Fin 4 → Plane) :
    P.price (raw (swap T)) x = P.price (swapRaw (weight e T)) x := by
  let f := four (F := fun i ↦ leg A B B A i ≃ phaseLeg A A i)
    (Equiv.refl A) e e (Equiv.refl A)
  apply placed_price_class_eq P x
  refine ofRaw_eq_iff.mpr (Raw.reindex_equivalent f ?_)
  intro z
  change swap T (z 0,z 1) (z 2,z 3) = weightedSwapEntry (weight e T) (z 0) (e (z 1)) (e (z 2)) (z 3)
  have aux (i l : A) (j k : B) : swap T (i,j) (k,l) =
      weightedSwapEntry (weight e T) i (e j) (e k) l := by
    by_cases h : i = l ∧ j = k
    · simp [swap, weightedSwapEntry, weight, h.1, h.2]
    · simp [swap, weightedSwapEntry, h]
  exact aux _ _ _ _

theorem phase_as_swap (P : Prices K) (e : B ≃ A) (T : Matrix A B K) (a b c d : Plane) :
    P.price (raw (phase T)) ![a,b,c,d] = P.price (swapRaw (weight e T)) ![a,b,d,c] :=
  (reorder_price P T a b c d).symm.trans (swap_price P e T _)

theorem wires (P : Prices K) [Nonempty A] (e : B ≃ A) (a b c d : Fourier.Plane.Point) :
    cost P (phase (Fourier.Plane.ones A B K)) a b c d =
      (Fourier.Plane.len a c + Fourier.Plane.len b d) * Real.logb 2 (Fintype.card A) := by
  unfold cost
  rw [phase_as_swap P e]
  exact (swapRaw_one_price (G := A) P ![site a,site b,site d,site c]).trans
    (by rw [← site_dist, ← site_dist]; rfl)

end SpectralCounting
