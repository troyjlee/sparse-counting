import SparseCounting.PriceScale
import SparseCounting.ProbRank

/-!
# The rectangle properties used by Williams

We use only nonzero matrices in the price laws. No convention for the
price of zero is needed. The geometric input consists of the two axis
values, the universal upper bound, the two subadditivity laws and
saturation on the target. See Section 2 of Williams and Section 2 of
The logarithmic exponent of finite Fourier transforms.
-/

noncomputable section
open Matrix Finset
namespace SparseCounting
namespace Fourier

variable {α β K : Type} [Fintype α] [Fintype β] [Field K]

def supportSize (M : Matrix α β K) : ℕ := failures (fun p : α × β ↦ M p.1 p.2 ≠ 0)

theorem support_pos {M : Matrix α β K} (hM : M ≠ 0) : 0 < supportSize M := by
  classical
  by_contra! h
  apply hM
  ext x y
  by_contra hxy
  have hpos : 0 < supportSize M := by
    rw [supportSize,failures_eq]
    refine sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨(x,y),mem_univ _,?_⟩
    change M x y ≠ 0 at hxy
    simp [hxy]
  exact hpos.not_ge h

theorem support_sub (F B : Matrix α β K) :
    supportSize (F-B) = failures (fun p : α × β ↦ B p.1 p.2 ≠ F p.1 p.2) := by
  unfold supportSize
  congr 1
  funext p
  simp [sub_eq_zero,ne_comm]

theorem positive_rank {M : Matrix α β K} (hM : M ≠ 0) : 0 < M.rank := by
  by_contra! h
  have hz := Nat.eq_zero_of_le_zero h
  obtain ⟨u,v,he⟩ := rank_factor M
  have : IsEmpty (Fin M.rank) := by rw [hz]; infer_instance
  apply hM
  ext x y
  rw [he, sum_of_isEmpty]
  rfl

theorem support_log {M : Matrix α β K} {N : ℕ} {a : ℝ}
    (hN : 0 < N) (hM : M ≠ 0)
    (h : (supportSize M : ℝ) ≤ 2^(-a) * (N : ℝ)^2) :
    Real.logb 2 (supportSize M) ≤ 2 * Real.logb 2 N - a := by
  have hp : (0 : ℝ) < supportSize M := Nat.cast_pos.mpr (support_pos hM)
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hp h
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_rpow (by norm_num) (by norm_num)] at hl
  push_cast at hl
  linarith

/-- Price properties for one format with m = log₂ N. The value at zero
is unconstrained, and is never used in a split or an addition. -/
structure RectanglePrice (α β K : Type) [Fintype α] [Fintype β] [Field K] (m : ℝ) where
  cost : Matrix α β K → ℝ → ℝ → ℝ
  rank_axis : ∀ {M}, M ≠ 0 → ∀ {w}, 0 ≤ w → cost M 0 w = w * Real.logb 2 M.rank
  support_axis : ∀ {M}, M ≠ 0 → ∀ {l}, 0 ≤ l → cost M l 0 = l * Real.logb 2 (supportSize M)
  upper : ∀ {M}, M ≠ 0 → ∀ {l w}, 0 ≤ l → 0 ≤ w →
    cost M l w ≤ (l + Real.sqrt (l^2 + w^2))*m
  split : ∀ {M}, M ≠ 0 → ∀ {l w l' w'}, 0 ≤ l → 0 ≤ w → 0 ≤ l' → 0 ≤ w' →
    cost M (l+l') (w+w') ≤ cost M l w + cost M l' w'
  add : ∀ {B E}, B ≠ 0 → E ≠ 0 → B+E ≠ 0 → ∀ {l w}, 0 ≤ l → 0 ≤ w → 0 < l+w →
    (2 : ℝ)^(cost (B+E) l w / (l+w)) ≤
      2^(cost B l w / (l+w)) + 2^(cost E l w / (l+w))

variable {m : ℝ}

/-- The target attains the universal geometric upper bound. -/
def Saturates (P : RectanglePrice α β K m) (F : Matrix α β K) : Prop :=
  F ≠ 0 ∧ ∀ {l w : ℝ}, 0 ≤ l → 0 ≤ w → P.cost F l w = (l + Real.sqrt (l^2 + w^2))*m

end Fourier
end SparseCounting
