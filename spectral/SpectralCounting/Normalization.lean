import SpectralCounting.Gates
import OAI.LinearAlgebra.SpectralBooks.PriceOrdinary

/-!
# A common normalization for sums of arbitrary gates

The occupied sites may coincide. The price of the shared binary label
determines the scale of the spectral point, so the same argument works
on a segment and on a rectangle.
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

private theorem raw_sum_restricts (X Y : Gate A B C D K) :
    (raw (X + Y)).Restricts ((raw X).add (raw Y)) :=
  ordinary_add_restricts (raw X).coeff (raw Y).coeff

theorem spectral_add (P : Prices K) (x : Fin 4 → Plane) {s : ℝ} (hs : 0 < s)
    (hd : P.price (Raw.diagonal (Fin 4) K (Fin 2)) x = s)
    {X Y : Gate A B C D K} (hx : X ≠ 0) (hy : Y ≠ 0) (hz : X + Y ≠ 0) :
    (2 : ℝ) ^ (P.price (raw (X+Y)) x / s) ≤
      2 ^ (P.price (raw X) x / s) + 2 ^ (P.price (raw Y) x / s) := by
  rcases placed_price_normalized_or_collapsed P x with h | ⟨φ,c,hc,h⟩
  · exact (hs.ne ((h _).symm.trans hd)).elim
  have scale : s = c := by
    rw [← hd, h, rawLogPrice, ofRaw_diagonal_eq_natCast]
    have hcast (n : ℕ) : φ.val (n : TensorClass.{0} (Fin 4) K) = n :=
      map_natCast (normalizedSpectrum.toRingHom φ) n
    rw [hcast]
    push_cast
    norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  have val (Z : Gate A B C D K) (hne : Z ≠ 0) :
      (2 : ℝ) ^ (P.price (raw Z) x / s) = (φ.val (ofRaw (raw Z)) : ℝ) := by
    rw [h, rawLogPrice, scale, mul_div_cancel_left₀ _ hc.ne',
      Real.rpow_logb (by norm_num) (by norm_num)]
    exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ _ (raw_ne hne))
  rw [val _ hz, val _ hx, val _ hy]
  have he := φ.2.2.2.2.2 _ _ (ofRaw_le_iff.mpr (raw_sum_restricts X Y))
  simpa only [ofRaw_add, φ.2.2.2.1, NNReal.coe_add] using NNReal.coe_le_coe.mpr he

end SpectralCounting
