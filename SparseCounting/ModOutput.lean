import SparseCounting.Counting

/-!
# Simultaneous residue outputs

Keep the existing table format. Labels above n have no terms, so the
polynomials for those residues are zero even when q is larger than n.
-/

open Finset
namespace SparseCounting
variable {p n T q E d : ℕ}

namespace Table
variable {K : Type*} [Field K]

def output (P : Table n K) (z : Bits n) (j : ℕ) : K :=
  ∑ t, if (P.label t).val = j then P.term z t else 0

def CorrectMod (P : Table n K) (q : ℕ) (z : Bits n) : Prop :=
  ∀ j : ℕ, P.output z j = if j = (weight z).val % q then 1 else 0

theorem correctMod_iff (P : Table n K) (q : ℕ) (z : Bits n) :
    P.CorrectMod q z ↔
      ∀ j : Fin (n+1), P.eval z j = if j.val = (weight z).val % q then 1 else 0 := by
  have he (j : Fin (n+1)) : P.output z j.val = P.eval z j := by
    simp only [output, eval, Fin.val_inj]
  constructor
  · exact fun h j ↦ (he j).symm.trans (h j.val)
  intro h j
  by_cases hj : j < n+1
  · exact (he ⟨j, hj⟩).trans (h _)
  have hx : (weight z).val % q < n+1 := (Nat.mod_le _ _).trans_lt (weight z).isLt
  have hl (t : Fin P.size) : (P.label t).val ≠ j :=
    ((P.label t).isLt.trans_le (le_of_not_gt hj)).ne
  simp [output, hl, (hx.trans_le (le_of_not_gt hj)).ne']

def groupMod (P : Table n K) (q : ℕ) : Table n K :=
  { P with label := fun t ↦ ⟨(P.label t).val % q, (Nat.mod_le _ _).trans_lt (P.label t).isLt⟩ }

/-- Grouping count indicators by residue preserves every term. -/
theorem Correct.groupMod {P : Table n K} {z : Bits n} (h : P.Correct z) (q : ℕ) :
    (P.groupMod q).CorrectMod q z := by
  intro j
  have he := P.read_correct (fun i ↦ if j = i.val % q then 1 else 0) h
  rw [read_eq_sum] at he
  refine Eq.trans ?_ he
  apply sum_congr rfl
  intro t _
  by_cases ht : j = (P.label t).val % q
  · simp [Table.groupMod, term, ht]
  · simp [Table.groupMod, ht, Ne.symm ht]

end Table

/-- Degree d and the same size factor per degree as a lookup at cutoff T. -/
def PredictsMod (p T n q E d : ℕ) [Fact p.Prime] : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Table n (ZMod p)),
    (∀ i, (P i).size ≤ 2 ^ ((Nat.log 2 T + 4101) * d)) ∧
    (∀ i, (P i).DegreeLE d) ∧
    ∀ z, E * failures (fun i ↦ ¬ (P i).CorrectMod q z) ≤ Fintype.card Ω

variable [Fact p.Prime]

theorem Predicts.modulo (h : Predicts p T n E d) (q : ℕ) : PredictsMod p T n q E d := by
  classical
  obtain ⟨Ω, fi, ne, P, hs, hd, he⟩ := h
  refine ⟨Ω, fi, ne, fun i ↦ (P i).groupMod q, hs, hd, ?_⟩
  intro z
  refine le_trans (Nat.mul_le_mul_left _ ?_) (he z)
  unfold failures
  apply Finset.card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact fun hc ↦ hi (hc.groupMod q)

end SparseCounting
