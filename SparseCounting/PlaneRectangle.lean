import SparseCounting.PhasePlane

/-!
# Rectangle upper bound from sharing two labels at one site
-/

noncomputable section
open Matrix
namespace SparseCounting
namespace Fourier
namespace Plane

variable {A B K : Type} [Fintype A] [Fintype B] [Field K] {H : Cost K} {m l w : ℝ}

theorem Copying.phase_upper (h : Copying H A B m) {T : Matrix A B K} (ht : T ≠ 0)
    (a b c d z : Point) : H (phase T) a b c d ≤ (semi a c z + semi b d z)*m := by
  have he : entryMul (ones A B K) T = T := by ext; simp [entryMul,ones]
  have hu := h.weight _ _ (he.symm ▸ ht : entryMul (ones A B K) T ≠ 0) a b c d z
  rw [he,h.wires] at hu
  unfold semi
  unfold excess at hu
  linarith

theorem side_len (w : ℝ) (hl : 0 ≤ l) :
    len (left w l) (left w 0) = l ∧ len (right w l) (right w 0) = l := by
  simp [len,left,right,Real.sqrt_sq hl]

theorem central_cost (w : ℝ) (hl : 0 ≤ l) :
    semi (left w l) (left w 0) (0,l/2) + semi (right w l) (right w 0) (0,l/2) =
      l+Real.sqrt (l^2+w^2) := by
  rw [semi,semi,(side_len w hl).1,(side_len w hl).2]
  simp only [len,left,right,sub_zero,zero_sub]
  ring_nf
  have he : Real.sqrt (l^2*(1/4)+w^2*(1/4)) = Real.sqrt (l^2+w^2)/2 := by
    rw [show l^2*(1/4)+w^2*(1/4) = (l^2+w^2)/2^2 by ring,
      Real.sqrt_div (by positivity),Real.sqrt_sq (by norm_num)]
  rw [add_comm (l^2*(1/4)),add_comm (l^2)] at he
  linarith

omit [Fintype A] [Fintype B] in
theorem phase_add (T D : Matrix A B K) : phase (T+D) = phase T + phase D := by
  classical
  ext i j
  by_cases h : i = j <;> simp [phase,h]

def rectangle (h : Copying H A B m) (hp : Placement H A B) : RectanglePrice A B K m where
  cost := rect H
  rank_axis := hp.rank
  support_axis := hp.support
  upper := by
    intro T ht l w hl _
    exact (h.phase_upper ht _ _ _ _ (0,l/2)).trans_eq (by rw [central_cost w hl])
  split := by
    intro T ht l w l' w' _ _ _ _
    have he (w l w' l' : ℝ) : left w l + left w' l' = left (w+w') (l+l') := by
      ext <;> simp [left]
      ring
    have hr (w l w' l' : ℝ) : right w l + right w' l' = right (w+w') (l+l') := by
      ext <;> simp [right]
      ring
    simpa only [rect,he,hr,zero_add] using hp.positions (phase_ne ht) (left w l) (right w l)
      (left w 0) (right w 0) (left w' l') (right w' l') (left w' 0) (right w' 0)
  add := by
    intro T D ht hd htd l w hl hw h0
    have hn := phase_ne htd
    rw [phase_add] at hn
    simpa only [rect,phase_add] using hp.spectral (phase_ne ht) (phase_ne hd) hn hl hw h0

end Plane
end Fourier
end SparseCounting
