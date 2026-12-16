import SparseCounting.EntryRank
import SparseCounting.Average

/-!
# Pointwise probabilistic rank and uniform approximation

The error of a pointwise predictor is bounded separately at each
entry. A fixed realization can instead be tested at a uniform entry.
-/

noncomputable section
open Finset Matrix
namespace SparseCounting

variable {α β K : Type} [Fintype α] [Fintype β] [Field K] {ε δ : ℝ} {R S : ℕ}

def PRankLE (F : Matrix α β K) (ε : ℝ) (R : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (M : Ω → Matrix α β K),
    (∀ i, (M i).rank ≤ R) ∧ ∀ x y, chance (fun i ↦ M i x y ≠ F x y) ≤ ε

def UniformRankLE (F : Matrix α β K) (ε : ℝ) (R : ℕ) : Prop :=
  ∃ M : Matrix α β K, M.rank ≤ R ∧
    chance (fun xy : α × β ↦ M xy.1 xy.2 ≠ F xy.1 xy.2) ≤ ε

theorem avg_fix {Ω : Type*} [Fintype Ω] [Nonempty Ω] {f : Ω → ℝ}
    (h : avg f ≤ ε) : ∃ i, f i ≤ ε := by
  rw [avg, div_le_iff₀ (by positivity), mul_comm] at h
  have he : ∑ i, f i ≤ ∑ _i : Ω, ε := by simpa using h
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty he
  exact ⟨i, hi⟩

variable {F : Matrix α β K}

omit [Fintype α] in
theorem PRankLE.mono (h : PRankLE F ε R) (he : ε ≤ δ) (hr : R ≤ S) : PRankLE F δ S := by
  obtain ⟨Ω, fi, ne, M, hd, hp⟩ := h
  exact ⟨Ω, fi, ne, M, fun i ↦ (hd i).trans hr, fun x y ↦ (hp x y).trans he⟩

theorem PRankLE.uniform [Nonempty α] [Nonempty β] (h : PRankLE F ε R) :
    UniformRankLE F ε R := by
  obtain ⟨Ω, fi, ne, M, hd, hp⟩ := h
  let bad (i : Ω) (xy : α × β) := M i xy.1 xy.2 ≠ F xy.1 xy.2
  have hu : avg (fun i ↦ chance (bad i)) ≤ ε := by
    rw [chance_swap]
    refine le_trans (avg_mono ?_) (avg_const (Ω := α × β) ε).le
    intro xy
    exact hp xy.1 xy.2
  obtain ⟨i, hi⟩ := avg_fix hu
  exact ⟨M i, hd i, hi⟩

omit [Fintype α] in
theorem PRankLE.submatrix {ι κ : Type} [Fintype κ]
    (h : PRankLE F ε R) (u : ι → α) (v : κ → β) :
    PRankLE (F.submatrix u v) ε R := by
  obtain ⟨Ω, fi, ne, M, hd, hp⟩ := h
  exact ⟨Ω, fi, ne, fun i ↦ (M i).submatrix u v,
    fun i ↦ ((M i).rank_submatrix_le _ _).trans (hd i), fun x y ↦ hp (u x) (v y)⟩

theorem PRankLE.affine (h : PRankLE F ε R) (a b : K) :
    PRankLE (Matrix.of fun x y ↦ a * F x y + b) ε (R+1) := by
  obtain ⟨Ω, fi, ne, M, hd, hp⟩ := h
  let C : Matrix α β K := Matrix.of fun _ _ ↦ b
  refine ⟨Ω, fi, ne, fun i ↦ a • M i + C, fun i ↦
    (rank_plus _ _).trans (Nat.add_le_add ((rank_scale a _).trans (hd i)) (rank_constant b)), ?_⟩
  intro x y
  exact (chance_mono fun i hi hxy ↦ hi (by simp [C, hxy])).trans (hp x y)

theorem PRankLE.pos (h : PRankLE F ε R) (he : ε < 1) {x : α} {y : β} (hf : F x y ≠ 0) :
    0 < R := by
  obtain ⟨Ω, fi, ne, M, hd, hp⟩ := h
  by_contra! hR
  have hbad (i : Ω) : M i x y ≠ F x y := by
    obtain ⟨u,v,hv⟩ := rank_factor (M i)
    have hz : (M i).rank = 0 := by have := hd i; omega
    have h0 : IsEmpty (Fin (M i).rank) := by rw [hz]; infer_instance
    rw [hv, sum_of_isEmpty]
    exact Ne.symm hf
  exact he.not_ge ((chance_true _ hbad).ge.trans (hp x y))

end SparseCounting
