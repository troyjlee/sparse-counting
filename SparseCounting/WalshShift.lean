import SparseCounting.RankUpper

/-!
# Uniform error equals pointwise probabilistic error for Walsh

Translate the two inputs independently by exclusive-or. A row factor
and a column factor exactly undo the change in the target.
-/

noncomputable section
open Matrix Finset
namespace SparseCounting
variable {K : Type} [Field K] {n : ℕ}

def bitShift (x : Bits n) : Equiv.Perm (Bits n) where
  toFun y i := x i ^^ y i
  invFun y i := x i ^^ y i
  left_inv y := by funext i; exact (show ∀ a b : Bool, (a ^^ (a ^^ b)) = b by decide) (x i) (y i)
  right_inv y := by funext i; exact (show ∀ a b : Bool, (a ^^ (a ^^ b)) = b by decide) (x i) (y i)

theorem bitShift_comm (x y : Bits n) : bitShift x y = bitShift y x := by
  funext i
  exact Bool.xor_comm _ _

theorem walsh_product (x y : Bits n) :
    walsh K n x y = ∏ i, if x i && y i then (-1 : K) else 1 := by
  rw [← prod_filter, prod_const]
  rfl

theorem walsh_shift (x y u v : Bits n) :
    walsh K n (bitShift u x) (bitShift v y) * (walsh K n x v * walsh K n u v * walsh K n u y) =
      walsh K n x y := by
  simp only [walsh_product, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  let f (a b : Bool) : K := if a && b then -1 else 1
  have h (a b c d : Bool) :
      f (c ^^ a) (d ^^ b) * (f a d * f c d * f c b) = f a b := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp [f]
  exact h (x i) (y i) (u i) (v i)

def shiftMatrix (M : Matrix (Bits n) (Bits n) K) (u v : Bits n) :=
  entryMul (M.submatrix (bitShift u) (bitShift v))
    (vecMulVec (fun x ↦ walsh K n x v * walsh K n u v) (fun y ↦ walsh K n u y))

theorem rank_shiftMatrix (M : Matrix (Bits n) (Bits n) K) (u v : Bits n) :
    (shiftMatrix M u v).rank ≤ M.rank := by
  refine (rank_entryMul _ _).trans ?_
  exact (Nat.mul_le_mul (M.rank_submatrix_le _ _) (rank_vecMulVec_le _ _)).trans_eq (mul_one _)

theorem walsh_uniform_iff (n : ℕ) (ε : ℝ) (R : ℕ) :
    UniformRankLE (walsh K n) ε R ↔ PRankLE (walsh K n) ε R := by
  refine ⟨?_, PRankLE.uniform⟩
  rintro ⟨M, hr, he⟩
  refine ⟨Bits n × Bits n, inferInstance, inferInstance, fun w ↦ shiftMatrix M w.1 w.2,
    fun w ↦ (rank_shiftMatrix M _ _).trans hr, ?_⟩
  intro x y
  let P (w : Bits n × Bits n) := M w.1 w.2 ≠ walsh K n w.1 w.2
  let e := Equiv.prodCongr (bitShift x) (bitShift y)
  refine le_trans (chance_mono ?_) ((chance_equiv e P).le.trans he)
  rintro ⟨u,v⟩ h
  change M (bitShift x u) (bitShift y v) ≠ walsh K n (bitShift x u) (bitShift y v)
  rw [bitShift_comm x u, bitShift_comm y v]
  intro hM
  apply h
  change M (bitShift u x) (bitShift v y) * _ = _
  rw [hM]
  exact walsh_shift _ _ _ _

end SparseCounting
