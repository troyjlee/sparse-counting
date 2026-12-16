import SparseCounting.Fiber
import SparseCounting.Pins
import SparseCounting.Vote

/-!
# Recovering a function of intersection size inside one fiber

All comparisons use submatrices of a single random matrix. The error
bound charges only the two comparisons per candidate in the true fiber.
-/

noncomputable section
open Matrix Finset
namespace SparseCounting
variable {K : Type} [Field K] {r n q R : ℕ} {ε : ℝ}

theorem binary_majAnd (K : Type) [Field K] (n : ℕ) : BinaryMatrix (majAnd K n) := by
  intro x y
  simp only [majAnd, of_apply, majority]
  split <;> simp

def comparison (K : Type) [Field K] (j : ℕ) (x y : Bits r) : K :=
  if j ≤ overlap x y then 1 else 0

def padded (n j : ℕ) (x : Bits r) : Bits n := pin (threshold n - j) x

theorem compare_pad (K : Type) [Field K] (hn : 4*r ≤ n) (hr : 1 ≤ r)
    {j : ℕ} (hj : j ≤ r+1) (x y : Bits r) :
    majAnd K n (padded n j x) (padded n j y) = comparison K j x y := by
  have ht : j ≤ threshold n := by unfold threshold; omega
  have hm : r + (threshold n - j) ≤ n := by unfold threshold; omega
  have he : intersection (padded n j x) (padded n j y) = padded n j (intersection x y) := by
    funext i
    simp only [intersection,padded,pin]
    split <;> simp
  rw [majAnd, of_apply, he, majority, padded, ones_pin hm, comparison, overlap]
  split_ifs <;> first | rfl | omega

variable (f : ℕ → K)

def recover (C : ℕ → Matrix (Bits r) (Bits r) K) (J : Finset (Fin (r+1))) :=
  ∑ j ∈ J, f j.val • (C j.val - C (j.val+1))

theorem rank_recover {C : ℕ → Matrix (Bits r) (Bits r) K} (h : ∀ j, (C j).rank ≤ R)
    (J : Finset (Fin (r+1))) : (recover f C J).rank ≤ J.card * (R+R) :=
  rank_sum_bound _ _ fun _ _ ↦ (rank_scale _ _).trans
    ((rank_minus _ _).trans (Nat.add_le_add (h _) (h _)))

theorem recover_correct (C : ℕ → Matrix (Bits r) (Bits r) K) (J : Finset (Fin (r+1)))
    (x y : Bits r) (hx : weight (intersection x y) ∈ J)
    (hc : ∀ j ∈ J, C j.val x y = comparison K j.val x y ∧
      C (j.val+1) x y = comparison K (j.val+1) x y) :
    recover f C J x y = f (overlap x y) := by
  let w := weight (intersection x y)
  have hw : w.val = overlap x y := rfl
  rw [recover, Matrix.sum_apply, sum_eq_single w]
  · obtain ⟨hl,hu⟩ := hc w hx
    rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hl, hu, hw]
    simp [comparison]
  · intro j hj hne
    obtain ⟨hl,hu⟩ := hc j hj
    have hne' : j.val ≠ overlap x y := fun h ↦ hne (Fin.ext (h.trans hw.symm))
    rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hl, hu]
    unfold comparison
    split_ifs <;> first | omega | simp
  · exact fun h ↦ (h hx).elim

theorem recover_error {Ω : Type} [Fintype Ω] (C : Ω → ℕ → Matrix (Bits r) (Bits r) K)
    (he : ∀ (j : ℕ), j ≤ r+1 → ∀ x y, chance (fun i ↦ C i j x y ≠ comparison K j x y) ≤ ε)
    (J : Finset (Fin (r+1))) (x y : Bits r) (hx : weight (intersection x y) ∈ J) :
    chance (fun i ↦ recover f (C i) J x y ≠ f (overlap x y)) ≤ J.card * (ε+ε) := by
  let bad (j : ℕ) (i : Ω) := C i j x y ≠ comparison K j x y
  let P (j : J) (i : Ω) := bad j.val.val i ∨ bad (j.val.val+1) i
  have h (j : J) : chance (P j) ≤ ε+ε := (chance_union _ _).trans
    (add_le_add (he _ j.val.isLt.le x y) (he _ j.val.isLt x y))
  refine (chance_mono (Q := fun i ↦ ∃ j, P j i) ?_).trans ((chance_exists_le P h).trans ?_)
  · intro i hi
    by_contra h'
    apply hi
    refine recover_correct f _ _ _ _ hx ?_
    intro j hj
    have hno : ¬ P ⟨j,hj⟩ i := fun he ↦ h' ⟨_,he⟩
    simpa [P,bad] using hno
  · rw [Fintype.card_coe]

end SparseCounting
