import SpectralCounting.Gates

/-! # Local changes of basis on the four legs -/

noncomputable section
open scoped Classical
open Matrix
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.LinearAlgebra.FiniteFourier
open SparseCounting SparseCounting.Fourier

namespace SpectralCounting
variable {K : Type} [Field K] {A B C D I J : Type}
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype I] [Fintype J]

local instance : DecidableEq (Fin 4) := Classical.decEq _

theorem gate_sum (X : Gate A B C D K) (f : (∀ i, (raw X).Leg i) → K) :
    (∑ z, (raw X).coeff z * f z) =
      ∑ p : A × B, ∑ q : C × D, X p q * f ((unpack A B C D).symm (p,q)) := by
  have h := (unpack A B C D).symm.sum_comp (fun z ↦ (raw X).coeff z * f z)
  exact h.symm.trans ((Fintype.sum_prod_type _).trans (by rfl))

theorem separate_id (A B K : Type) [Field K] [DecidableEq A] [DecidableEq B] :
    separate (1 : Matrix A A K) (1 : Matrix B B K) = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [separate, Matrix.one_apply, Prod.ext_iff, ite_and]
  split_ifs <;> rfl

/-- Each of the four external legs is acted on by a separate map.
The output maps have their old coordinates on the rows. -/
theorem local_restriction {E F : Type} [Fintype E] [Fintype F]
    (U : Matrix I A K) (V : Matrix J B K) (X : Gate A B C D K)
    (W : Matrix C E K) (Z : Matrix D F K) :
    (raw (separate U V * X * separate W Z)).Restricts (raw X) := by
  let M := four (F := fun i ↦ leg I J E F i → leg A B C D i → K)
    U V W.transpose Z.transpose
  refine ⟨M, fun x ↦ ?_⟩
  refine Eq.trans ?_ (gate_sum X (fun z ↦ ∏ i, M i (x i) (z i))).symm
  change (separate U V * X * separate W Z) (x 0,x 1) (x 2,x 3) = _
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Fin.prod_univ_four]
  change U (x 0) p.1 * V (x 1) p.2 * X p q * (W q.1 (x 2) * Z q.2 (x 3)) =
    X p q * (U (x 0) p.1 * V (x 1) p.2 * W q.1 (x 2) * Z q.2 (x 3))
  ring

theorem pre (P : Prices K) (U : Matrix I A K) (V : Matrix J B K) (X : Gate A B C D K)
    (a b c d : Fourier.Plane.Point) :
    cost P (separate U V * X) a b c d ≤ cost P X a b c d := by
  have h := local_restriction U V X (1 : Matrix C C K) (1 : Matrix D D K)
  rw [separate_id, Matrix.mul_one] at h
  exact placed_price_mono P _ h

theorem post (P : Prices K) (X : Gate A B C D K) (U : Matrix C I K) (V : Matrix D J K)
    (a b c d : Fourier.Plane.Point) :
    cost P (X * separate U V) a b c d ≤ cost P X a b c d := by
  have h := local_restriction (1 : Matrix A A K) (1 : Matrix B B K) X U V
  rw [separate_id, Matrix.one_mul] at h
  exact placed_price_mono P _ h

end SpectralCounting
