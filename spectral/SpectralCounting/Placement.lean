import SpectralCounting.Normalization
import OAI.LinearAlgebra.FiniteFourier.RadialPlaneLaws
import OAI.LinearAlgebra.FiniteFourier.RectangleWidth
import OAI.LinearAlgebra.FiniteFourier.PhaseRegroup

/-!
# The placement laws in the counting coordinates

The counting rectangle has its lower side at height zero. The upstream
rectangle is centered at the origin. Subadditivity and zero price for a
single occupied site imply invariance under the common translation.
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

open SparseCounting.Fourier.Plane

def corners (l w : ℝ) : Fin 4 → Plane :=
  ![site (left w l), site (right w l), site (left w 0), site (right w 0)]

variable {P : Prices K}

theorem translate (laws : FourierPlaneLaws P) (T : Raw.{0} (Fin 4) K)
    (x : Fin 4 → Plane) (v : Plane) :
    P.price T (x + fun _ ↦ v) = P.price T x := by
  have hs := (laws.sublinear T).add_le
  refine le_antisymm ((hs _ _).trans_eq (by rw [P.collapsed, add_zero])) ?_
  have h := hs (x + fun _ ↦ v) (fun _ ↦ -v)
  rw [add_assoc, show (fun _ : Fin 4 ↦ v) + (fun _ ↦ -v) = 0 by
    funext i; exact add_neg_cancel v, add_zero, P.collapsed, add_zero] at h
  exact h

theorem centered (laws : FourierPlaneLaws P) (T : Raw.{0} (Fin 4) K) (l w : ℝ) :
    P.price T (corners l w) = P.price T (rectangleSites l w) := by
  have he : corners l w = rectangleSites l w + fun _ ↦ site (0,l/2) := by
    funext i
    apply PiLp.ext
    intro j
    fin_cases i <;> fin_cases j <;> simp [corners, rectangleSites, left, right, site] <;> ring
  rw [he, translate laws]

theorem phase_rect (laws : FourierPlaneLaws P) (T : Matrix A B K) (l w : ℝ) :
    rect (cost P) T l w = rectanglePrice (fourierPhasePrice P) T l w :=
  (centered laws (raw (phase T)) l w).trans (phase_price P T _)

theorem count_support (T : Matrix A B K) :
    supportSize T = ∑ i, (Finset.univ.filter fun j ↦ T i j ≠ 0).card := by
  rw [supportSize, failures_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := Finset.sum_boole (R := ℕ) (fun j ↦ T i j ≠ 0) Finset.univ
  rw [Nat.cast_id] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
  by_cases he : T i j = 0 <;> simp [he]

theorem placement (laws : FourierPlaneLaws P) :
    Placement (cost P) A B where
  rank {T} _ {w} hw := (phase_rect laws T 0 w).trans (fourierPhasePrice_height_zero P T hw)
  support {T} _ {l} hl := by
    rw [phase_rect laws, fourierPhasePrice_width_zero P T hl, count_support]
  positions {X} _ a b c d p q u v := by
    let x := ![site a, site b, site c, site d]
    let y := ![site p, site q, site u, site v]
    have he : ![site (a+p), site (b+q), site (c+u), site (d+v)] = x+y := by
      simp only [site_add]
      funext i
      fin_cases i <;> rfl
    unfold cost
    rw [he]
    exact (laws.sublinear (raw X)).add_le x y
  spectral {X Y} hx hy hz {l w} hl hw hs := by
    have hd := (centered laws (Raw.diagonal (Fin 4) K (Fin 2)) l w).trans
      (rectangle_diagonal_price P laws.flat hl hw)
    exact spectral_add P (corners l w) hs hd hx hy hz

end SpectralCounting
