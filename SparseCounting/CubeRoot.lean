import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Ring

/-!
# A nontrivial cube root in characteristic two
-/

open Polynomial
namespace SparseCounting

theorem cube_root_exists (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] :
    ∃ ζ : K, ζ^3 = 1 ∧ ζ ≠ 1 := by
  let P : K[X] := X^2 + (X+C 1)
  have hd : 0 < P.natDegree := by
    unfold P
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_add_C,natDegree_X_pow]; decide),
      natDegree_X_pow]
    decide
  obtain ⟨ζ,hζ⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.mp hd).ne'
  have h : ζ^2 + (ζ+1) = 0 := by simpa [P,IsRoot] using hζ
  refine ⟨ζ,?_,?_⟩
  · calc
      _ = (ζ-1)*(ζ^2+(ζ+1))+1 := by ring
      _ = _ := by rw [h,mul_zero,zero_add]
  · intro he
    have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
    rw [he,one_pow,one_add_one_eq_two,h2,add_zero] at h
    exact one_ne_zero h

end SparseCounting
