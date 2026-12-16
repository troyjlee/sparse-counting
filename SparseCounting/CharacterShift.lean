import SparseCounting.ProductRank

/-!
# Uniform and pointwise error for a bicharacter
-/

noncomputable section
open Matrix Finset
namespace SparseCounting
variable {α β K : Type} [Fintype α] [Fintype β] [AddCommGroup α] [AddCommGroup β] [Field K]

structure IsBicharacter (T : Matrix α β K) : Prop where
  nonzero : ∀ x y, T x y ≠ 0
  rows : ∀ x u y, T (x+u) y = T x y * T u y
  cols : ∀ x y v, T x (y+v) = T x y * T x v

variable {T : Matrix α β K}

omit [Fintype α] [Fintype β] in
theorem IsBicharacter.tensor (h : IsBicharacter T) (n : ℕ) : IsBicharacter (tensorTable T n) := by
  constructor
  · intro x y
    rw [tensorTable,of_apply,prod_ne_zero_iff]
    exact fun i _ ↦ h.nonzero (x i) (y i)
  · intro x u y
    simp only [tensorTable,of_apply,Pi.add_apply,h.rows,prod_mul_distrib]
  · intro x y v
    simp only [tensorTable,of_apply,Pi.add_apply,h.cols,prod_mul_distrib]

omit [Fintype α] [Fintype β] in
theorem IsBicharacter.shift (h : IsBicharacter T) (x u : α) (y v : β) :
    T (x+u) (y+v) * ((T x v * T u v)⁻¹ * (T u y)⁻¹) = T x y := by
  rw [h.rows,h.cols,h.cols]
  have hx := h.nonzero x v
  have hu := h.nonzero u v
  have hy := h.nonzero u y
  field_simp

theorem IsBicharacter.uniform_iff (h : IsBicharacter T) (ε : ℝ) (R : ℕ) :
    UniformRankLE T ε R ↔ PRankLE T ε R := by
  refine ⟨?_, PRankLE.uniform⟩
  rintro ⟨M,hr,he⟩
  let D (w : α × β) := entryMul
    (M.submatrix (fun x ↦ x+w.1) (fun y ↦ y+w.2))
    (vecMulVec (fun x ↦ (T x w.2 * T w.1 w.2)⁻¹) (fun y ↦ (T w.1 y)⁻¹))
  refine ⟨α × β,inferInstance,inferInstance,D,?_,?_⟩
  · intro w
    unfold D
    refine (rank_entryMul _ _).trans ?_
    exact (Nat.mul_le_mul ((M.rank_submatrix_le _ _).trans hr)
      (rank_vecMulVec_le _ _)).trans_eq (mul_one _)
  · intro x y
    let P (w : α × β) := M w.1 w.2 ≠ T w.1 w.2
    let e := Equiv.prodCongr (Equiv.addLeft x) (Equiv.addLeft y)
    refine le_trans (chance_mono ?_) ((chance_equiv e P).le.trans he)
    rintro ⟨u,v⟩ hw
    change M (x+u) (y+v) ≠ T (x+u) (y+v)
    intro heq
    apply hw
    change M (x+u) (y+v) * _ = _
    rw [heq]
    exact h.shift x u y v

theorem IsBicharacter.measure_iff (h : IsBicharacter T) {ε : ℝ} (he : 0 ≤ ε) (R : ℕ) :
    UniformRankLE T ε R ↔ MeasureRankLE T ε R :=
  ⟨fun hu ↦ ((h.uniform_iff _ _).mp hu).to_measure, fun hm ↦ hm.uniform he⟩

end SparseCounting
