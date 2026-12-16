import SpectralCounting.LocalMaps
import OAI.LinearAlgebra.FiniteFourier.PhaseContraction

/-!
# Contracting two arbitrary gates

We group the legs at six formal sites. At each intermediate site the
local map pairs the two matching basis elements. The boundary sites
preserve their coordinates. The price inequality then holds for arbitrary
locations of the six sites, even when some locations coincide.
-/

noncomputable section
open scoped Classical
open Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
open SparseCounting SparseCounting.Fourier

namespace SpectralCounting
variable {K : Type} [Field K] {A B C D I J : Type}
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype I] [Fintype J]

private def delta {L : Type} (u v : L) : K := if u = v then 1 else 0

private theorem delta_pair {L M : Type} (x y : L × M) :
    delta x y = (delta x.1 y.1 : K) * delta x.2 y.2 := by
  simp only [delta, Prod.ext_iff]
  split_ifs <;> simp_all

private theorem paired_sum (X : Gate A B I J K) (Y : Gate I J C D K)
    (p : A × B) (q : C × D) :
    (X * Y) p q = ∑ l : (A × B) × (I × J), ∑ r : (I × J) × (C × D),
      X l.1 l.2 * Y r.1 r.2 * (delta p l.1 * delta l.2 r.1 * delta q r.2) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := A × B) (α₂ := I × J)]
  simp_rw [Fintype.sum_prod_type (α₁ := I × J) (α₂ := C × D)]
  simp [delta, mul_ite]

private abbrev Over (A B C D : Type) (f : Fin 4 → Fin 6) (s : Fin 6) :=
  (i : {j // f j = s}) → leg A B C D i.val

private def pairAt (s : Fin 6) :
    Over A B C D phaseBoundarySites s →
    Over A B I J phaseInputSites s × Over I J C D phaseOutputSites s → K := by
  revert s
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (fun i ↦ i.elim0))))))
  · exact fun x z ↦ delta (x ⟨0,rfl⟩) (z.1 ⟨0,rfl⟩)
  · exact fun x z ↦ delta (x ⟨1,rfl⟩) (z.1 ⟨1,rfl⟩)
  · exact fun _ z ↦ delta (z.1 ⟨2,rfl⟩) (z.2 ⟨0,rfl⟩)
  · exact fun _ z ↦ delta (z.1 ⟨3,rfl⟩) (z.2 ⟨1,rfl⟩)
  · exact fun x z ↦ delta (x ⟨2,rfl⟩) (z.2 ⟨2,rfl⟩)
  · exact fun x z ↦ delta (x ⟨3,rfl⟩) (z.2 ⟨3,rfl⟩)

private def indices (X : Gate A B I J K) (Y : Gate I J C D K) :
    (((A × B) × (I × J)) × ((I × J) × (C × D))) ≃
      (∀ s, (((raw X).group phaseInputSites).mul ((raw Y).group phaseOutputSites)).Leg s) :=
  let left := (unpack A B I J).symm.trans (groupIndexEquiv phaseInputSites (raw X).Leg)
  let right := (unpack I J C D).symm.trans (groupIndexEquiv phaseOutputSites (raw Y).Leg)
  (left.prodCongr right).trans (Equiv.arrowProdEquivProdArrow (Fin 6)
    ((raw X).group phaseInputSites).Leg ((raw Y).group phaseOutputSites).Leg).symm

local instance : DecidableEq (Fin 6) := Classical.decEq _

private theorem pair_sum (X : Gate A B I J K) (Y : Gate I J C D K)
    (f : (∀ s, (((raw X).group phaseInputSites).mul ((raw Y).group phaseOutputSites)).Leg s) → K) :
    (∑ z, f z) = ∑ l : (A × B) × (I × J), ∑ r : (I × J) × (C × D),
      f (indices X Y (l,r)) :=
  ((indices X Y).sum_comp f).symm.trans (Fintype.sum_prod_type _)

theorem join_restriction (X : Gate A B I J K) (Y : Gate I J C D K) :
    ((raw (X * Y)).group phaseBoundarySites).Restricts
      (((raw X).group phaseInputSites).mul ((raw Y).group phaseOutputSites)) := by
  refine ⟨pairAt (A := A) (B := B) (C := C) (D := D) (I := I) (J := J) (K := K), fun x ↦ ?_⟩
  let p : A × B := (x 0 ⟨0,rfl⟩,x 1 ⟨1,rfl⟩)
  let q : C × D := (x 4 ⟨2,rfl⟩,x 5 ⟨3,rfl⟩)
  refine (paired_sum X Y p q).trans ?_
  let Z := ((raw X).group phaseInputSites).mul ((raw Y).group phaseOutputSites)
  let M := pairAt (A := A) (B := B) (C := C) (D := D) (I := I) (J := J) (K := K)
  refine Eq.trans ?_ (pair_sum X Y (fun z ↦ Z.coeff z * ∏ s, M s (x s) (z s))).symm
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fin.prod_univ_six, delta_pair p, delta_pair l.2, delta_pair q]
  change _ = X l.1 l.2 * Y r.1 r.2 *
    (delta p.1 l.1.1 * delta p.2 l.1.2 * delta l.2.1 r.1.1 * delta l.2.2 r.1.2 *
      delta q.1 r.2.1 * delta q.2 r.2.2)
  simp only [mul_assoc]

theorem join (P : Prices K) (X : Gate A B I J K) (Y : Gate I J C D K) (h : X * Y ≠ 0)
    (a b c d u v : Fourier.Plane.Point) :
    cost P (X * Y) a b c d ≤ cost P X a b u v + cost P Y u v c d := by
  have hx : X ≠ 0 := by rintro rfl; simp at h
  have hy : Y ≠ 0 := by rintro rfl; simp at h
  let x := ![site a,site b,site u,site v,site c,site d]
  have hb : x ∘ phaseBoundarySites = ![site a,site b,site c,site d] := by
    funext i; fin_cases i <;> rfl
  have hi : x ∘ phaseInputSites = ![site a,site b,site u,site v] := by
    funext i; fin_cases i <;> rfl
  have ho : x ∘ phaseOutputSites = ![site u,site v,site c,site d] := by
    funext i; fin_cases i <;> rfl
  have hp := placed_price_mono P x (join_restriction X Y)
  rw [placed_price_mul P x _ _ (((raw X).group_ne_zero_iff _).mpr (raw_ne hx))
      (((raw Y).group_ne_zero_iff _).mpr (raw_ne hy)),
    ← P.group, ← P.group, ← P.group, hb, hi, ho] at hp
  exact hp

theorem contractions (P : Prices K) : Fourier.Plane.Contractions (cost P) where
  pre U V X _ := pre P U V X
  post X U V _ := post P X U V
  join X Y h := join P X Y h

end SpectralCounting
