import SparseCounting.Rank

/-!
# Rank calculus for entrywise operations

A rank factorization over the original field suffices, including in
positive characteristic. No bound on the matrix dimensions enters.
-/

open Matrix Finset
namespace SparseCounting
variable {α β K : Type*} [Fintype α] [Fintype β] [Field K]

theorem rank_factor (M : Matrix α β K) :
    ∃ (u : α → Fin M.rank → K) (v : Fin M.rank → β → K),
      ∀ x y, M x y = ∑ i, u x i * v i y := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols]
  let W := Submodule.span K (Set.range M.col)
  let b := Module.finBasis K W
  let c (y : β) : W := ⟨M.col y, Submodule.subset_span ⟨y,rfl⟩⟩
  refine ⟨fun x i ↦ (b i).val x, fun i y ↦ b.repr (c y) i, ?_⟩
  intro x y
  have h := congrArg (fun w : W ↦ w.val x) (b.sum_repr (c y))
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul] at h
  exact h.symm.trans (sum_congr rfl fun _ _ ↦ mul_comm _ _)

omit [Fintype α] in
theorem rank_terms {ι : Type*} [Fintype ι] (M : Matrix α β K)
    (u : α → ι → K) (v : ι → β → K) (h : ∀ x y, M x y = ∑ i, u x i * v i y) :
    M.rank ≤ Fintype.card ι := by
  have he : M = Matrix.of u * Matrix.of v := by ext; exact h _ _
  rw [he]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem rank_plus (M N : Matrix α β K) : (M + N).rank ≤ M.rank + N.rank := by
  obtain ⟨u,v,h⟩ := rank_factor M
  obtain ⟨w,t,g⟩ := rank_factor N
  let I := Fin M.rank ⊕ Fin N.rank
  have hc : M.rank + N.rank = Fintype.card I := by simp [I]
  rw [hc]
  unfold I
  refine rank_terms _ (fun x ↦ Sum.elim (u x) (w x)) (Sum.elim v t) ?_
  intro x y
  simp only [Matrix.add_apply, h x y, g x y, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem rank_scale (a : K) (M : Matrix α β K) : (a • M).rank ≤ M.rank := by
  obtain ⟨u,v,h⟩ := rank_factor M
  refine le_trans (rank_terms _ (fun x i ↦ a * u x i) v ?_) (Fintype.card_fin _).le
  intro x y
  simp only [Matrix.smul_apply, smul_eq_mul, h x y, mul_sum, mul_assoc]

theorem rank_minus (M N : Matrix α β K) : (M - N).rank ≤ M.rank + N.rank := by
  rw [sub_eq_add_neg, ← neg_one_smul K N]
  exact (rank_plus _ _).trans (Nat.add_le_add_left (rank_scale _ _) _)

def entryMul (M N : Matrix α β K) : Matrix α β K := Matrix.of fun x y ↦ M x y * N x y

theorem rank_entryMul (M N : Matrix α β K) : (entryMul M N).rank ≤ M.rank * N.rank := by
  obtain ⟨u,v,h⟩ := rank_factor M
  obtain ⟨w,t,g⟩ := rank_factor N
  let I := Fin M.rank × Fin N.rank
  have hc : M.rank * N.rank = Fintype.card I := by simp [I]
  rw [hc]
  unfold I
  refine rank_terms _ (fun x i ↦ u x i.1 * w x i.2) (fun i y ↦ v i.1 y * t i.2 y) ?_
  intro x y
  simp only [entryMul, Matrix.of_apply, h x y, g x y, Fintype.sum_prod_type, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem rank_sum_bound {ι : Type*} (S : Finset ι) (M : ι → Matrix α β K)
    {r : ℕ} (h : ∀ i ∈ S, (M i).rank ≤ r) : (∑ i ∈ S, M i).rank ≤ S.card * r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact (rank_plus _ _).trans (Nat.add_le_add (h i (mem_insert_self _ _))
      (ih (fun j hj ↦ h j (mem_insert_of_mem hj))))

omit [Fintype α] in
theorem rank_constant (c : K) : (Matrix.of (fun _ : α ↦ fun _ : β ↦ c)).rank ≤ 1 := by
  simpa [vecMulVec] using rank_vecMulVec_le (fun _ : α ↦ c) (fun _ : β ↦ (1 : K))

end SparseCounting
