import SparseCounting.PlaneRectangle

/-!
# The price forced by two phases

At the origin two diameter wires can be reweighted for free. Applying
the reciprocal weights gives a lower bound for a weighted swap. The
second phase of any realization can be supplied by two shared labels.
-/

noncomputable section
open Matrix
namespace SparseCounting
namespace Fourier
namespace Plane

variable {A B K : Type} [Fintype A] [Fintype B] [Field K] {H : Cost K} {m : ℝ}

theorem diameter (p : Point) : len p (-p) = 2 * len p 0 := by
  simp only [len,Prod.fst_neg,Prod.snd_neg,Prod.fst_zero,Prod.snd_zero,sub_zero]
  rw [show (p.1 - -p.1)^2 + (p.2 - -p.2)^2 = 2^2 * (p.1^2+p.2^2) by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]

theorem free_center (p : Point) : excess p (-p) 0 = 0 := by
  have h : len (-p) 0 = len p 0 := by simp [len]
  rw [excess,diameter,h]
  ring

theorem Copying.swap_lower [Nonempty A] [Nonempty B] (h : Copying H A B m)
    {W : Matrix A B K} (hw : ∀ i j, W i j ≠ 0) (p q : Point) :
    (2 * len p 0 + 2 * len q 0)*m ≤ H (swap W) p q (-q) (-p) := by
  let D := Matrix.of (fun i j ↦ (W i j)⁻¹)
  have he : entryMul W D = ones A B K := by
    ext i j
    exact mul_inv_cancel₀ (hw i j)
  have hn : entryMul W D ≠ 0 := by
    rw [he]
    obtain ⟨i⟩ := ‹Nonempty A›
    obtain ⟨j⟩ := ‹Nonempty B›
    exact fun h0 ↦ one_ne_zero (α := K) (congrArg (fun M : Matrix A B K ↦ M i j) h0)
  have hu := h.weight W D hn p q (-p) (-q) 0
  rw [he,h.wires,free_center,free_center,diameter,diameter] at hu
  rw [h.reorder]
  linarith

omit [Fintype A] [Fintype B] in
theorem phase_zero : phase (0 : Matrix A B K) = 0 := by
  classical
  ext i j
  by_cases he : i = j <;> simp [phase,he]

theorem swap_bound [Nonempty A] [Nonempty B] (h : Copying H A B m)
    (h' : Copying H B A m) (hc : Contractions H) {T : Matrix A B K}
    (ht : T ≠ 0) (hs : TwoPhaseSwap T) (a b c d p q z : Point) :
    (2 * len p 0 + 2 * len q 0)*m ≤ H (phase T) a b c d +
      (excess a c p + excess b d q + (semi c (-q) z + semi d (-p) z))*m := by
  obtain ⟨D,U,V,R,S,U',V',W,hw,he⟩ := hs
  have hn := swap_ne hw
  rw [← he] at hn
  have h1 : separate U V * phase T * separate R S ≠ 0 := by
    intro h0
    rw [h0,Matrix.zero_mul] at hn
    contradiction
  have h0 : separate U V * phase T ≠ 0 := by
    intro hx
    rw [hx,Matrix.zero_mul] at h1
    contradiction
  have h2 : phase D * separate U' V' ≠ 0 := by
    intro hx
    rw [hx,Matrix.mul_zero] at hn
    contradiction
  have hd : D ≠ 0 := by
    intro hx
    rw [hx,phase_zero,Matrix.zero_mul] at h2
    contradiction
  have hlo := h'.swap_lower hw p q
  rw [← he] at hlo
  have hu := hlo.trans (hc.join _ _ hn p q (-q) (-p) c d)
  have hx := (hc.post _ _ _ h1 p q c d).trans
    ((hc.pre _ _ _ h0 p q c d).trans (h.move ht a b c d p q))
  have hy := (hc.post _ _ _ h2 c d (-q) (-p)).trans (h'.phase_upper hd c d (-q) (-p) z)
  exact (hu.trans (add_le_add hx hy)).trans_eq (by ring)

end Plane
end Fourier
end SparseCounting
