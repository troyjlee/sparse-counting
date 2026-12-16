import SparseCounting.RankUpper

/-!
# Lifting a rank predictor along a field homomorphism

For the lower bound we only need an upper bound on the rank after
extension. Transporting a factorization proves exactly this direction.
-/

noncomputable section
open Matrix
namespace SparseCounting
variable {α β K L : Type} [Fintype α] [Fintype β] [Field K] [Field L]

theorem rank_map_le (φ : K →+* L) (M : Matrix α β K) :
    (M.map φ).rank ≤ M.rank := by
  obtain ⟨u,v,h⟩ := rank_factor M
  refine (rank_terms _ (fun x i ↦ φ (u x i)) (fun i y ↦ φ (v i y)) ?_).trans_eq
    (Fintype.card_fin _)
  intro x y
  rw [Matrix.map_apply,h,map_sum]
  simp only [map_mul]

theorem PRankLE.map {F : Matrix α β K} {ε : ℝ} {R : ℕ}
    (h : PRankLE F ε R) (φ : K →+* L) : PRankLE (F.map φ) ε R := by
  obtain ⟨Ω,fi,ne,M,hr,he⟩ := h
  refine ⟨Ω,fi,ne, fun i ↦ (M i).map φ, fun i ↦ (rank_map_le φ _).trans (hr i),?_⟩
  intro x y
  exact (chance_mono fun i hi heq ↦ hi (congrArg φ heq)).trans (he x y)

theorem PRankLE.extend_majAnd {n R : ℕ} {ε : ℝ} (h : PRankLE (majAnd K n) ε R)
    (φ : K →+* L) : PRankLE (majAnd L n) ε R := by
  have he : (majAnd K n).map φ = majAnd L n := by
    ext x y
    simp [majAnd,majority,apply_ite φ]
  rw [← he]
  exact h.map φ

end SparseCounting
