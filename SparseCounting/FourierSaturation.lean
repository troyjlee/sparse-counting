import SparseCounting.PlaneEstimate
import SparseCounting.FourierSwap

/-!
# Full price of a character table

This gives an alternative to using the rectangle saturation theorem
as an external input. Williams's Appendix A argument works at every
aspect ratio and with distinct group and character registers.
-/

noncomputable section
namespace SparseCounting
namespace Fourier
namespace Plane
variable {A B K : Type} [Fintype A] [Fintype B] [Field K] {H : Cost K} {m : ℝ}

/-- Any nonzero first phase of a two-phase weighted swap saturates. -/
theorem saturation [Nonempty A] [Nonempty B] (hm : 0 ≤ m)
    (h : Copying H A B m) (h' : Copying H B A m)
    (hp : Placement H A B) (hc : Contractions H) {T : Matrix A B K}
    (ht : T ≠ 0) (hs : TwoPhaseSwap T) : Saturates (rectangle h hp) T := by
  refine ⟨ht,?_⟩
  intro l w hl hw
  refine le_antisymm ((rectangle h hp).upper ht hl hw) ?_
  by_cases hd : 0 < Real.sqrt (l^2+w^2)
  · refine force_price hm hd (Real.sq_sqrt (by positivity)) ?_
    intro t ht'
    have hi := swap_bound h h' hc ht hs (left w l) (right w l) (left w 0)
      (right w 0) (far w l t) (reflect (far w l t)) (crossing l t)
    have he : len (reflect (far w l t)) 0 = len (far w l t) 0 := by
      have h0 : reflect 0 = 0 := by simp [reflect]
      simpa only [h0] using len_reflect (far w l t) 0
    rw [he,radial w l ht'.le,total_excess w hl ht'] at hi
    exact hi
  · have he : l^2+w^2 ≤ 0 := le_of_not_gt (fun h ↦ hd (Real.sqrt_pos.mpr h))
    have h0 : l = 0 := by nlinarith [sq_nonneg w]
    have h1 : w = 0 := by nlinarith [sq_nonneg l]
    rw [h0,h1,(rectangle h hp).rank_axis ht le_rfl]
    norm_num

end Plane

open Plane

/-- The external input for the two-phase proof. It refers to placed
tensors, copying and contraction, with no assumption about characters,
saturation or rigidity. Only the square, nonempty formats are needed. -/
def SpectralPlane : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K], ∃ H : Cost K, Contractions H ∧
    ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B],
      Fintype.card A = Fintype.card B →
      Copying H A B (Real.logb 2 (Fintype.card A)) ∧ Placement H A B

theorem SpectralPlane.rectangles (plane : SpectralPlane) : RectangleGeometry := by
  intro A B K _ _ _ _ _ T ht
  have hb : Nonempty B := Fintype.card_pos_iff.mp (by rw [ht.square]; exact Fintype.card_pos)
  obtain ⟨H,hc,h⟩ := plane K
  obtain ⟨h1,hp⟩ := h A B ht.square.symm
  have h2 := (h B A ht.square).1
  rw [ht.square] at h2
  have hm := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
    (show (1 : ℝ) ≤ Fintype.card A by exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card A))
  have hT : T ≠ 0 := by
    obtain ⟨b⟩ := hb
    exact fun he ↦ ht.entry_ne 0 b (congrArg (fun M : Matrix A B K ↦ M 0 b) he)
  exact ⟨_,saturation hm h1 h2 hp hc hT ht.two_phase⟩

end Fourier
end SparseCounting
