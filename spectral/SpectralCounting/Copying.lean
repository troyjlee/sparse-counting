import SpectralCounting.CommonSite
import OAI.LinearAlgebra.FiniteFourier.CopyMove

/-! # Copying and the price of moving the two inputs -/

noncomputable section
open scoped Classical
open Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
open SparseCounting SparseCounting.Fourier

namespace SpectralCounting
variable {K : Type} [Field K] {A B : Type}
  [Fintype A] [Fintype B]

theorem move (P : Prices K) [Nonempty A] (e : B ≃ A) (T : Matrix A B K)
    (a b c d p q : Fourier.Plane.Point) :
    cost P (phase T) p q c d ≤ cost P (phase T) a b c d +
      (Fourier.Plane.excess a c p + Fourier.Plane.excess b d q) * Real.logb 2 (Fintype.card A) := by
  let M := T.submatrix (Equiv.refl A) e.symm
  have h := fourierPhasePrice_longMove (planeCopying_of_spectralPrices P)
    M (site a) (site b) (site c) (site d) (site p) (site q)
  unfold cost
  rw [phase_price, phase_price]
  unfold M at h
  rw [fourierPhasePrice_reindex, fourierPhasePrice_reindex,
    ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    dist_comm (site p) (site a), dist_comm (site p) (site c),
    dist_comm (site q) (site b), dist_comm (site q) (site d)] at h
  simp only [site_dist] at h
  refine h.trans_eq ?_
  unfold Fourier.Plane.excess
  ring

theorem copying (P : Prices K) [Nonempty A] (h : Fintype.card A = Fintype.card B) :
    Fourier.Plane.Copying (cost P) A B (Real.logb 2 (Fintype.card A)) := by
  let e := Fintype.equivOfCardEq h.symm
  exact {
    wires := wires P e
    reorder := fun T a b c d ↦ reorder_price P T (site a) (site b) (site c) (site d)
    move := fun {T} _ ↦ move P e T
    weight := fun T D _ ↦ multiplier P e T D
  }

end SpectralCounting
