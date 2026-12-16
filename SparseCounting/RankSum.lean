import SparseCounting.Amplify

/-!
# Sums of independently sampled predictors
-/

noncomputable section
open Matrix Finset
namespace SparseCounting
variable {α β K : Type} [Fintype α] [Fintype β] [Field K]
  {F G : Matrix α β K} {R S : ℕ} {ε δ : ℝ}

theorem PRankLE.plus (h : PRankLE F ε R) (g : PRankLE G δ S) :
    PRankLE (F+G) (ε+δ) (R+S) := by
  obtain ⟨Ω,fi,ne,M,hr,he⟩ := h
  obtain ⟨Δ,fj,nj,N,hs,hd⟩ := g
  refine ⟨Ω × Δ,inferInstance,inferInstance,fun w ↦ M w.1 + N w.2,
    fun w ↦ (rank_plus _ _).trans (Nat.add_le_add (hr _) (hs _)),?_⟩
  intro x y
  let P i := M i x y ≠ F x y
  let Q j := N j x y ≠ G x y
  refine le_trans (chance_mono ?_) ((chance_union (fun w : Ω × Δ ↦ P w.1)
    (fun w ↦ Q w.2)).trans ?_)
  · intro w hw
    by_contra! hn
    simp only [P,Q,ne_eq,not_not] at hn
    exact hw (congrArg₂ (· + ·) hn.1 hn.2)
  · rw [chance_fst,chance_snd]
    exact add_le_add (he x y) (hd x y)

theorem PRankLE.scale (h : PRankLE F ε R) (a : K) : PRankLE (a • F) ε R := by
  obtain ⟨Ω,fi,ne,M,hr,he⟩ := h
  refine ⟨Ω,fi,ne,fun i ↦ a • M i,fun i ↦ (rank_scale _ _).trans (hr i),?_⟩
  intro x y
  refine le_trans (chance_mono ?_) (he x y)
  exact fun i hi heq ↦ hi (congrArg (a * ·) heq)

theorem prank_sum {ι : Type} (T : Finset ι) (M : ι → Matrix α β K)
    (h : ∀ i ∈ T, PRankLE (M i) ε R) : PRankLE (∑ i ∈ T, M i) (T.card * ε) (T.card * R) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [sum_empty,card_empty,Nat.cast_zero,zero_mul]
    refine ⟨Unit,inferInstance,inferInstance,fun _ ↦ 0,by simp,?_⟩
    intro x y
    exact (chance_false _ (by simp)).le
  | @insert i T hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,add_mul,one_mul,one_mul,add_comm _ ε,add_comm _ R]
    exact (h i (mem_insert_self _ _)).plus (ih (fun j hj ↦ h j (mem_insert_of_mem hj)))

end SparseCounting
