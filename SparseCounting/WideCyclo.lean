import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring

/-!
# Scaled interpolation without division

The first b powers of a primitive qth root determine polynomials through
degree b−1. The interpolation below recovers q times the polynomial.
There are exactly b nodes even when the ambient order q is much larger.
All of the formulas are integral, including their coefficients.
-/

noncomputable section
open Finset Polynomial
namespace SparseCounting.Wide.Cyclo

variable {A : Type*} [CommRing A] {q b i j : ℕ} {z : A}

/-- Lagrange numerator with all unused differences pre-multiplied.
The erasures make the splitting of the full product explicit. -/
def basis (q b : ℕ) (z : A) (i : ℕ) : A[X] :=
  C (z^i * ∏ j ∈ (range q).erase i \ (range b).erase i, (z^i-z^j)) *
    Lagrange.nodal ((range b).erase i) (fun j ↦ z^j)

theorem basis_at_other (q : ℕ) (z : A) (hj : j < b) (hne : j ≠ i) :
    eval (z^j) (basis q b z i) = 0 := by
  have hj' : j ∈ (range b).erase i := mem_erase.mpr ⟨hne,mem_range.mpr hj⟩
  rw [basis,eval_mul,Lagrange.eval_nodal_at_node hj',mul_zero]

theorem distinct_powers (hz : IsPrimitiveRoot z q) (hb : b ≤ q) :
    Set.InjOn (fun i : ℕ ↦ z^i) (range b : Finset ℕ) := by
  intro i hi j hj he
  exact hz.pow_inj ((mem_range.mp hi).trans_le hb) ((mem_range.mp hj).trans_le hb) he

variable [IsDomain A]

theorem full_nodal (hq : 0 < q) (hz : IsPrimitiveRoot z q) :
    Lagrange.nodal (range q) (fun i ↦ z^i) = X^q - C 1 := by
  apply eq_of_degree_le_of_eval_index_eq (range q) (distinct_powers hz le_rfl)
  · rw [Lagrange.degree_nodal]
  · rw [Lagrange.degree_nodal,card_range,degree_X_pow_sub_C hq]
  · rw [Lagrange.nodal_monic.leadingCoeff,
      (monic_X_pow_sub_C (1 : A) hq.ne').leadingCoeff]
  · intro i hi
    rw [Lagrange.eval_nodal_at_node hi,eval_sub,eval_X_pow,eval_C,
      ← pow_mul, Nat.mul_comm i q, pow_mul, hz.pow_eq_one, one_pow, sub_self]

theorem basis_at_node (hz : IsPrimitiveRoot z q) (hb : b ≤ q) (hi : i < b) :
    eval (z^i) (basis q b z i) = (q : A) := by
  have hq : 0 < q := by omega
  have hin : i ∈ range q := mem_range.mpr (hi.trans_le hb)
  have hsub := erase_subset_erase i (range_mono hb)
  rw [basis,eval_mul,eval_C,Lagrange.eval_nodal,mul_assoc,prod_sdiff hsub,
    ← Lagrange.eval_nodal (v := fun j ↦ z^j),
    ← Lagrange.eval_nodal_derivative_eval_node_eq hin, full_nodal hq hz,
    map_sub, derivative_C, sub_zero, derivative_X_pow, eval_mul, eval_C, eval_X_pow]
  rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hq,
    ← pow_mul, Nat.mul_comm i q, pow_mul, hz.pow_eq_one, one_pow, mul_one]

theorem basis_degree (q : ℕ) (z : A) (hi : i < b) :
    (basis q b z i).natDegree ≤ b-1 := by
  unfold basis
  refine (natDegree_C_mul_le _ _).trans_eq ?_
  rw [Lagrange.natDegree_nodal,card_erase_of_mem (mem_range.mpr hi),card_range]

/-- The interpolation identity over an integral domain. -/
theorem interpolate_domain (hz : IsPrimitiveRoot z q) (hb : b ≤ q) (f : A[X])
    (hf : f.natDegree < b) :
    (∑ i ∈ range b, C (eval (z^i) f) * basis q b z i) = C (q : A) * f := by
  apply eq_of_degrees_lt_of_eval_index_eq (range b) (distinct_powers hz hb)
  · have hd : (∑ i ∈ range b, C (eval (z^i) f) * basis q b z i).natDegree ≤ b-1 :=
      natDegree_sum_le_of_forall_le _ _ fun i hi ↦
        (natDegree_C_mul_le _ _).trans (basis_degree q z (mem_range.mp hi))
    rw [card_range]
    apply degree_le_natDegree.trans_lt
    exact_mod_cast (show _ < b from hd.trans_lt (by omega))
  · rw [card_range]
    apply degree_le_natDegree.trans_lt
    exact_mod_cast ((natDegree_C_mul_le (q:A) f).trans_lt hf)
  · intro j hj
    rw [eval_finsetSum,sum_eq_single_of_mem j hj]
    · rw [eval_mul,eval_C,basis_at_node hz hb (mem_range.mp hj),eval_mul,eval_C,mul_comm]
    · intro i _ hne
      rw [eval_mul,basis_at_other q z (mem_range.mp hj) hne.symm,mul_zero]

/-- The full grid annihilates every positive degree below q. -/
theorem powers_domain (hz : IsPrimitiveRoot z q) (hi : 0 < i) (hi' : i < q) :
    ∑ j ∈ range q, (z^j)^i = 0 := by
  simp_rw [← pow_mul, Nat.mul_comm _ i, pow_mul]
  refine (mul_eq_zero.mp ?_).resolve_left
    (sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt hi.ne' hi'))
  rw [mul_geom_sum, ← pow_mul, Nat.mul_comm i q, pow_mul, hz.pow_eq_one, one_pow, sub_self]

end SparseCounting.Wide.Cyclo
