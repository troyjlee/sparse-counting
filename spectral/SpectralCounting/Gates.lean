import SparseCounting.PhasePlane
import OAI.LinearAlgebra.FiniteFourier.PhasePrice

/-!
# The tensor of a gate

The first two sites carry the inputs. Our matrices index inputs by rows,
so their coefficients appear in input-output order. For a diagonal gate
this agrees with the upstream controlled phase.
-/

noncomputable section
open scoped Classical
open Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
open SparseCounting SparseCounting.Fourier


namespace SpectralCounting
variable {K : Type} [Field K] {A B C D : Type}
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]

abbrev Prices (K : Type) [Field K] := SpectralPlacementPrices K Plane

def site (a : Fourier.Plane.Point) : Plane := WithLp.toLp 2 ![a.1,a.2]

theorem site_dist (a b : Fourier.Plane.Point) : dist (site a) (site b) = Fourier.Plane.len a b := by
  simp [site, Fourier.Plane.len, PiLp.dist_eq_of_L2, Fin.sum_univ_two, Real.dist_eq]

theorem site_add (a b : Fourier.Plane.Point) : site (a+b) = site a + site b := by
  ext i
  fin_cases i <;> rfl

def four {F : Fin 4 → Sort*} (a : F 0) (b : F 1) (c : F 2) (d : F 3) : ∀ i, F i :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i ↦ i.elim0))))

def leg (A B C D : Type) : Fin 4 → Type := ![A,B,C,D]

instance finiteLeg (i : Fin 4) : Fintype (leg A B C D i) :=
  four (F := fun j ↦ Fintype (leg A B C D j)) (inferInstance : Fintype A)
    (inferInstance : Fintype B) (inferInstance : Fintype C) (inferInstance : Fintype D) i

def raw (X : Gate A B C D K) : Raw (Fin 4) K where
  Leg := leg A B C D
  finiteLeg := finiteLeg
  coeff z := X (z 0,z 1) (z 2,z 3)

abbrev Tuple4 (A B C D : Type) := ∀ i, leg A B C D i

def unpack (A B C D : Type) : Tuple4 A B C D ≃ (A × B) × (C × D) where
  toFun z := ((z 0,z 1),(z 2,z 3))
  invFun z := four z.1.1 z.1.2 z.2.1 z.2.2
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem raw_ne {X : Gate A B C D K} (hX : X ≠ 0) : (raw X).coeff ≠ 0 := by
  intro h
  apply hX
  ext i j
  exact congrFun h ((unpack A B C D).symm (i,j))

def cost (P : Prices K) : Fourier.Plane.Cost K :=
  fun X a b c d ↦ P.price (raw X) ![site a,site b,site c,site d]

theorem phase_price (P : Prices K) (T : Matrix A B K) (x : Fin 4 → Plane) :
    P.price (raw (phase T)) x = fourierPhasePrice P T x := by
  apply placed_price_class_eq P x
  refine ofRaw_eq_iff.mpr (Raw.reindex_equivalent (fun _ ↦ Equiv.refl _) ?_)
  intro z
  refine Eq.trans ?_ (phaseRaw_coeff T z).symm
  change phase T (z 0,z 1) (z 2,z 3) = phaseEntry T (z 0) (z 1) (z 2) (z 3)
  simp [phase,diagonal_apply,phaseEntry, Prod.ext_iff]

end SpectralCounting
