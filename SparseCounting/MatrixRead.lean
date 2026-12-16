import SparseCounting.Comparisons

/-!
# Reading matrix-valued labels from a residue predictor

A rank-one term of the table multiplies a single label matrix. Summing
over terms avoids paying a factor for all the possible residues.
-/

noncomputable section
open Matrix Finset
namespace SparseCounting
variable {K : Type} [Field K] {r q R : ℕ}

def Table.matrixRead (P : Table r K) (D : ℕ → Matrix (Bits r) (Bits r) K) :=
  Matrix.of fun x y ↦ P.read (fun j ↦ D j.val x y) (intersection x y)

theorem Table.rank_matrixRead (P : Table r K) {D : ℕ → Matrix (Bits r) (Bits r) K}
    (hd : ∀ s, (D s).rank ≤ R) : (P.matrixRead D).rank ≤ P.size * R := by
  let A (t : Fin P.size) := vecMulVec (fun x ↦ P.term x t)
    (fun y ↦ monomial K (P.vars t) y)
  have he : P.matrixRead D = ∑ t, entryMul (A t) (D (P.label t).val) := by
    ext x y
    rw [Table.matrixRead, of_apply, Table.read_eq_sum, Matrix.sum_apply]
    apply sum_congr rfl
    intro t _
    simp only [entryMul, of_apply, A, vecMulVec_apply, Table.term, monomial,
      intersection, bit_and, prod_mul_distrib]
    ring
  rw [he]
  refine (rank_sum_bound _ _ (r := R) ?_).trans_eq (by simp)
  intro t _
  exact (rank_entryMul _ _).trans ((Nat.mul_le_mul (rank_vecMulVec_le _ _) (hd _)).trans_eq
    (one_mul _))

theorem Table.matrixRead_mod {P : Table r K} {x y : Bits r}
    (hg : P.CorrectMod q (intersection x y)) (D : ℕ → Matrix (Bits r) (Bits r) K) :
    P.matrixRead D x y = D (overlap x y % q) x y :=
  Table.read_mod hg (fun s ↦ D s x y)

variable {Ω Δ : Type} [Fintype Ω] [Fintype Δ] [Nonempty Ω] [Nonempty Δ]
  {ε δ : ℝ}

theorem matrixRead_error {t : K} (P : Ω → Table r K) (D : Δ → ℕ → Matrix (Bits r) (Bits r) K)
    (x y : Bits r) (hp : chance (fun i ↦ ¬ (P i).CorrectMod q (intersection x y)) ≤ ε)
    (hd : chance (fun i ↦ D i (overlap x y % q) x y ≠ t) ≤ δ) :
    chance (fun w : Ω × Δ ↦ (P w.1).matrixRead (D w.2) x y ≠ t) ≤ ε+δ := by
  let A (i : Ω) := ¬ (P i).CorrectMod q (intersection x y)
  let B (j : Δ) := D j (overlap x y % q) x y ≠ t
  refine le_trans (chance_mono ?_) ((chance_union (fun w : Ω × Δ ↦ A w.1)
    (fun w ↦ B w.2)).trans ?_)
  · intro w hw
    by_cases h : (P w.1).CorrectMod q (intersection x y)
    · right
      rwa [Table.matrixRead_mod h] at hw
    · exact Or.inl h
  · rw [chance_fst, chance_snd]
    exact add_le_add hp hd

/-- Fix the coins after charging the uniform mass of an exceptional set. -/
theorem uniform_exception {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {F : Matrix α β K} (M : Ω → Matrix α β K) (bad : α × β → Prop)
    (hr : ∀ i, (M i).rank ≤ R) (hb : chance bad ≤ δ) (he : 0 ≤ ε)
    (h : ∀ x y, ¬ bad (x,y) → chance (fun i ↦ M i x y ≠ F x y) ≤ ε) :
    UniformRankLE F (δ+ε) R := by
  let P (i : Ω) (xy : α × β) := M i xy.1 xy.2 ≠ F xy.1 xy.2
  have hu : avg (fun i ↦ chance (P i)) ≤ δ+ε := by
    rw [chance_swap]
    refine le_trans (avg_mono (g := fun xy ↦ flag (bad xy) + ε) ?_) ?_
    · rintro ⟨x,y⟩
      by_cases hxy : bad (x,y)
      · rw [flag_true hxy]
        exact (chance_le_one _).trans (le_add_of_nonneg_right he)
      · rw [flag_false hxy, zero_add]
        exact h x y hxy
    · rw [avg_add, avg_const]
      exact add_le_add hb le_rfl
  obtain ⟨i,hi⟩ := avg_fix hu
  exact ⟨M i, hr i, hi⟩

end SparseCounting
