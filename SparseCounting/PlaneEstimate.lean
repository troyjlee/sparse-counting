import SparseCounting.PlanePaths

/-!
# A finite estimate for the four distances in Appendix A

Instead of expanding the lengths asymptotically, use the exact sum
of their squares. The loss after multiplication by 2 t is independent
of t, so a finite choice of t rules out every positive gap.
-/

noncomputable section
namespace SparseCounting
namespace Fourier
namespace Plane

def travel (w l t : ℝ) : ℝ :=
  let p := far w l t
  let c := left w 0
  len (left w l) p + len c p + len c (-reflect p) + len c (-p)

theorem total_excess (w : ℝ) {l t : ℝ} (hl : 0 ≤ l) (ht : 0 < t) :
    let a := left w l
    let b := right w l
    let c := left w 0
    let d := right w 0
    let p := far w l t
    let q := reflect p
    let z := crossing l t
    excess a c p + excess b d q + (semi c (-q) z + semi d (-p) z) = travel w l t - l := by
  dsimp only
  rw [trapezoid w l ht,excess,excess,(side_len w hl).1,(side_len w hl).2,
    ← reflect_left w l,← reflect_left w 0,len_reflect,len_reflect]
  unfold travel
  ring

theorem four_squares (w l t : ℝ) :
    let p := far w l t
    let c := left w 0
    len (left w l) p ^ 2 + len c p ^ 2 + len c (-reflect p) ^ 2 + len c (-p) ^ 2 =
      (4*t^2-2*t+1)*(l^2+w^2) := by
  simp only [len_sq,left,far,reflect,Prod.fst_neg,Prod.snd_neg]
  ring

theorem travel_estimate (w l t : ℝ) {d : ℝ} (hd : d^2 = l^2+w^2) :
    2*t*d * travel w l t ≤ (8*t^2-2*t+1)*d^2 := by
  let p := far w l t
  let c := left w 0
  have h (x : ℝ) : 2*t*d*x ≤ x^2 + (t*d)^2 := by nlinarith [sq_nonneg (x-t*d)]
  have he := four_squares w l t
  rw [← hd] at he
  unfold travel
  dsimp only [c,p] at *
  linarith only [he,h (len (left w l) (far w l t)), h (len (left w 0) (far w l t)),
    h (len (left w 0) (-reflect (far w l t))), h (len (left w 0) (-far w l t))]

theorem force_price {w l m d cost : ℝ} (hm : 0 ≤ m) (hd : 0 < d) (he : d^2 = l^2+w^2)
    (h : ∀ t : ℝ, 0 < t → (2*(t*d)+2*(t*d))*m ≤ cost + (travel w l t-l)*m) :
    (l+d)*m ≤ cost := by
  have bound (t : ℝ) (ht : 0 < t) : 2*t*((l+d)*m-cost) ≤ d*m := by
    have hu := mul_le_mul_of_nonneg_left (h t ht) (show 0 ≤ 2*t*d by positivity)
    have hs := mul_le_mul_of_nonneg_right (travel_estimate w l t he) hm
    apply le_of_mul_le_mul_left _ hd
    linarith only [hu,hs]
  by_contra! hg
  let gap := (l+d)*m-cost
  have hp : 0 < gap := sub_pos.mpr hg
  have hu := bound ((d*m+1)/gap) (by positivity)
  change 2*((d*m+1)/gap)*gap ≤ d*m at hu
  rw [mul_assoc,div_mul_cancel₀ _ hp.ne'] at hu
  linarith [mul_nonneg hd.le hm]

end Plane
end Fourier
end SparseCounting
