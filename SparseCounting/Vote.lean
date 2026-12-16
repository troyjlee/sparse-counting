import SparseCounting.ProbRank

/-!
# Three independent votes

A single incorrect prediction may be any field element. The Boolean
majority polynomial still returns the target if two votes are correct.
-/

noncomputable section
open Matrix Finset
namespace SparseCounting

theorem chance_indep {Ω Δ : Type*} [Fintype Ω] [Fintype Δ] (P : Ω → Prop) (Q : Δ → Prop) :
    chance (fun w : Ω × Δ ↦ P w.1 ∧ Q w.2) = chance P * chance Q := by
  have h (i j) : flag (P i ∧ Q j) = flag (P i) * flag (Q j) := by
    by_cases hi : P i
    · rw [flag_true hi, one_mul, and_iff_right hi]
    · rw [flag_false hi, zero_mul, flag_false (fun h ↦ hi h.1)]
  unfold chance avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]
  simp only [h, ← mul_sum, ← sum_mul]

def twoBad {Ω : Type*} (P : Ω → Prop) (w : Ω × Ω × Ω) : Prop :=
  (P w.1 ∧ ¬ (¬ P w.2.1 ∧ ¬ P w.2.2)) ∨ (¬ P w.1 ∧ P w.2.1 ∧ P w.2.2)

theorem chance_twoBad {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop)
    (hp : chance P ≤ 4/9) : chance (twoBad P) ≤ 19/20 * chance P := by
  unfold twoBad
  refine (chance_union _ _).trans ?_
  rw [chance_indep P (fun w : Ω × Ω ↦ ¬ (¬ P w.1 ∧ ¬ P w.2)),
    chance_indep (fun i ↦ ¬ P i) (fun w : Ω × Ω ↦ P w.1 ∧ P w.2),
    chance_compl (fun w : Ω × Ω ↦ ¬ P w.1 ∧ ¬ P w.2),
    chance_indep (fun i ↦ ¬ P i) (fun i ↦ ¬ P i), chance_indep, chance_compl]
  have h : 3 * chance P - 2 * chance P ^ 2 ≤ 19/20 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 3-2*(4/9+chance P) by linarith)]
  linarith only [mul_le_mul_of_nonneg_right h (chance_nonneg P)]

variable {α β K : Type} [Fintype α] [Fintype β] [Field K] {R : ℕ}

def vote (A B C : Matrix α β K) :=
  entryMul A B + entryMul B C + entryMul A C - (2 : K) • entryMul (entryMul A B) C

theorem rank_vote {A B C : Matrix α β K} (ha : A.rank ≤ R) (hb : B.rank ≤ R)
    (hc : C.rank ≤ R) (hr : 1 ≤ R) : (vote A B C).rank ≤ 4 * R ^ 3 := by
  have ab := (rank_entryMul A B).trans (Nat.mul_le_mul ha hb)
  have bc := (rank_entryMul B C).trans (Nat.mul_le_mul hb hc)
  have ac := (rank_entryMul A C).trans (Nat.mul_le_mul ha hc)
  have abc := (rank_entryMul (entryMul A B) C).trans (Nat.mul_le_mul ab hc)
  unfold vote
  refine (rank_minus _ _).trans ((Nat.add_le_add ((rank_plus _ _).trans
    (Nat.add_le_add ((rank_plus _ _).trans (Nat.add_le_add ab bc)) ac))
    ((rank_scale _ _).trans abc)).trans ?_)
  nlinarith [Nat.mul_le_mul_left (R * R) hr]

def BinaryMatrix (F : Matrix α β K) : Prop := ∀ x y, F x y = 0 ∨ F x y = 1

variable {F : Matrix α β K} {ε : ℝ}

theorem PRankLE.three (h : PRankLE F ε R) (hf : BinaryMatrix F) (he : ε ≤ 4/9) (hr : 1 ≤ R) :
    PRankLE F (19/20 * ε) (4 * R ^ 3) := by
  obtain ⟨Ω,fi,ne,M,hd,hp⟩ := h
  refine ⟨Ω × Ω × Ω,inferInstance,inferInstance,fun w ↦ vote (M w.1) (M w.2.1) (M w.2.2),
    fun w ↦ rank_vote (hd _) (hd _) (hd _) hr, ?_⟩
  intro x y
  refine le_trans (chance_mono ?_) ((chance_twoBad _ ((hp x y).trans he)).trans
    (mul_le_mul_of_nonneg_left (hp x y) (by norm_num)))
  rintro ⟨i,j,k⟩ hbad
  by_contra hh
  simp only [twoBad, ne_eq, not_not] at hh
  apply hbad
  have hm : M i x y = F x y ∧ M j x y = F x y ∨ M j x y = F x y ∧ M k x y = F x y ∨
      M i x y = F x y ∧ M k x y = F x y := by tauto
  rcases hm with ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩ <;> rcases hf x y with hxy | hxy <;>
    simp [vote, entryMul, u, v, hxy] <;> ring

end SparseCounting
