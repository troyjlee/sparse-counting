import SparseCounting.FiniteCoins
import SparseCounting.RectangleTest
import SparseCounting.Amplify

/-!
# Public-coin rectangle protocols and probabilistic rank

Cost c means that for each outcome of the public randomness the
accepting set is the union of at most 2^c rectangles. Empty rectangles
can pad shorter lists. Complementation is applied to the target.
-/

noncomputable section
open Matrix Finset MeasureTheory
namespace SparseCounting
variable {α β : Type} [Fintype α] [Fintype β] {F : Matrix α β (ZMod 3)} {c : ℕ}

def complementMatrix (F : Matrix α β (ZMod 3)) := Matrix.of fun x y ↦ 1 - F x y

def AMCostLE (F : Matrix α β (ZMod 3)) (c : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (U : Ω → Rectangles α β (2^c)),
    ∀ x y, μ.real {i | (U i).answer x y ≠ F x y} ≤ 1/3

def CoAMCostLE (F : Matrix α β (ZMod 3)) (c : ℕ) : Prop :=
  AMCostLE (complementMatrix F) c

theorem rectangle_budget (c : ℕ) :
    2*(2^c)^2 + (2^c)^4 + 1 ≤ (2 : ℕ)^(4*c+2) := by
  have he : 2^c > (0 : ℕ) := by positivity
  have h : (2^c)^2 ≤ (2^c)^4 := Nat.pow_le_pow_right he (by decide)
  have h4 : 0 < (2^c)^4 := by positivity
  rw [pow_add, Nat.mul_comm 4, pow_mul]
  omega

theorem rectangle_rank {Ω : Type} [Fintype Ω] [Nonempty Ω] {k : ℕ}
    (U : Ω → Rectangles α β k)
    (h : ∀ x y, chance (fun i ↦ (U i).answer x y ≠ F x y) ≤ 3/8) :
    PRankLE F (4/9) (2*k^2+k^4) := by
  let T := Rectangles.Coeffs k
  refine ⟨Ω × T × T, inferInstance, inferInstance, fun w ↦ (U w.1).test w.2,
    fun w ↦ (U _).rank_test _, ?_⟩
  intro x y
  rw [chance_product (fun i w ↦ (U i).test w x y ≠ F x y)]
  refine (avg_mono (fun i ↦ (U i).test_error x y (F x y))).trans ?_
  rw [avg_add, avg_const, avg_mul]
  change 1/9 + chance (fun i ↦ (U i).answer x y ≠ F x y) * (8/9) ≤ 4/9
  linarith [h x y]

theorem AMCostLE.rank (h : AMCostLE F c) : PRankLE F (4/9) (2*(2^c)^2+(2^c)^4) := by
  obtain ⟨Ω,ms,μ,pm,U,h⟩ := h
  obtain ⟨Δ,fi,ne,f,hf⟩ := finite_coins μ
    (fun xy : α × β ↦ fun i ↦ (U i).answer xy.1 xy.2 ≠ F xy.1 xy.2)
    (fun xy ↦ h xy.1 xy.2) (show (0 : ℝ) < 1/24 by norm_num)
  exact rectangle_rank (U ∘ f) fun x y ↦ (hf (x,y)).trans (by norm_num)

theorem public_rank (h : AMCostLE F c ∨ CoAMCostLE F c) : PRankLE F (4/9) (2^(4*c+2)) := by
  rcases h with h | h
  · exact h.rank.mono le_rfl ((Nat.le_succ _).trans (rectangle_budget c))
  · have hp := (AMCostLE.rank h).affine (-1) 1
    have he : (Matrix.of fun x y ↦ -1 * complementMatrix F x y + 1) = F := by
      ext x y
      simp only [complementMatrix,of_apply]
      ring
    rw [he] at hp
    exact hp.mono le_rfl (rectangle_budget c)

end SparseCounting
