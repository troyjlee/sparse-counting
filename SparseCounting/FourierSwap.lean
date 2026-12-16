import SparseCounting.FourierInverse
import SparseCounting.PhaseGates

/-!
# A two-phase swap without a self-duality choice

This extends the Walsh calculation of Williams, Appendix A. Keep the
two registers on different alphabets. For the first phase use the
character table T. For the second use its transpose with the group
index negated. If U is the inverse, the two cancellations use T U and
U T. The output on (x,y) is the swapped pair (y,x) weighted by T(-y,x).
-/

noncomputable section
open Matrix Finset
namespace SparseCounting
namespace Fourier
variable {α β K : Type} [Fintype α] [Fintype β] [AddCommGroup α] [Field K]
  {T : Matrix α β K} {U : Matrix β α K}

def firstGate (T : Matrix α β K) (U : Matrix β α K) :=
  separate T.transpose T * phase T * separate T U

def secondGate (T : Matrix α β K) (U : Matrix β α K) :=
  phase (Matrix.of fun u v ↦ T (-v) u) *
    separate (Matrix.of fun u c ↦ U u (-c)) U.transpose

theorem firstGate_apply [DecidableEq α] (ht : IsCharacterTable T) (hu : T * U = 1)
    (x u : β) (y v : α) :
    firstGate T U (x,y) (u,v) = T (v-y) x * T (v-y) u := by
  rw [firstGate,Matrix.mul_apply,Fintype.sum_prod_type]
  calc
    _ = ∑ a, T a x * T a u * (T * U) (a+y) v := by
      refine sum_congr rfl ?_
      intro a _
      rw [Matrix.mul_apply,mul_sum]
      refine sum_congr rfl ?_
      intro b _
      rw [phase_right,ht.row_add]
      simp only [separate,of_apply,transpose_apply]
      ring
    _ = _ := by
      rw [hu,Fintype.sum_eq_single (v-y)]
      · rw [sub_add_cancel,Matrix.one_apply_eq,mul_one]
      · intro a ha
        have hn : a+y ≠ v := fun h ↦ ha (eq_sub_of_add_eq h)
        simp [hn]

theorem swap_product [DecidableEq α] [DecidableEq β]
    (ht : IsCharacterTable T) (hu : T * U = 1) (hv : U * T = 1) :
    firstGate T U * secondGate T U = swap (Matrix.of fun x y ↦ T (-y) x) := by
  ext ⟨x,y⟩ ⟨c,d⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_comm]
  calc
    _ = ∑ v, U d v * T (v-y) x * (T * U) (-y) (-c) := by
      refine sum_congr rfl ?_
      intro v _
      rw [Matrix.mul_apply,mul_sum]
      refine sum_congr rfl ?_
      intro u _
      have he : T (v-y) u * T (-v) u = T (-y) u := by
        rw [← ht.row_add,show v-y + -v = -y by abel]
      rw [firstGate_apply ht hu,secondGate,phase_left,← he]
      simp only [separate,of_apply,transpose_apply]
      ring
    _ = (U * T) d x * T (-y) x * (T * U) (-y) (-c) := by
      rw [Matrix.mul_apply (M := U) (N := T),sum_mul,sum_mul]
      apply sum_congr rfl
      intro v _
      rw [sub_eq_add_neg,ht.row_add]
      ring
    _ = _ := by
      rw [hu,hv,Matrix.one_apply,Matrix.one_apply,swap,of_apply]
      by_cases hx : x = d <;> by_cases hy : y = c <;> simp [hx,hy,eq_comm]

theorem IsCharacterTable.two_phase (ht : IsCharacterTable T) : TwoPhaseSwap T := by
  classical
  obtain ⟨U,hu,hv⟩ := ht.inverse
  exact ⟨Matrix.of fun u v ↦ T (-v) u,T.transpose,T,T,U,
    Matrix.of fun u c ↦ U u (-c),U.transpose,Matrix.of fun x y ↦ T (-y) x,
    fun x y ↦ ht.entry_ne (-y) x,swap_product ht hu hv⟩

end Fourier
end SparseCounting
