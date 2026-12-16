import SparseCounting
import SpectralCounting.Contraction
import SpectralCounting.Copying
import SpectralCounting.Placement

/-!
# From a convex placement price to the spectral plane

This file checks the whole translation independently of the large
existence proof. Its only input is the statement of the upstream
`matrix_spectral_plane` theorem. No Fourier price formula is used.
-/

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
open SparseCounting SparseCounting.Fourier

namespace SpectralCounting

theorem of_convex_planes (planes : ∀ (F : Type) [Field F], ∃ P : Prices F,
    ∀ {ι : Type} [Fintype ι] (T : Raw.{0} ι F), ConvexOn ℝ Set.univ (P.price T)) :
    Fourier.SpectralPlane := by
  intro F _ _
  obtain ⟨P,hP⟩ := planes F
  let Q := tangentPlane P
  have hQ : FourierPlaneLaws Q := tangentPlane_fourierPlaneLaws P hP
  refine ⟨cost Q, contractions Q, ?_⟩
  intro R S _ _ _ _ h
  exact ⟨copying Q h, placement hQ⟩

end SpectralCounting
