import SparseCounting.WideCycloIntegral

/-!
# Scaled transforms over an arbitrary base

These identities allow torsion and zero divisors in the coefficient ring.
The convolution uses exactly a + b − 1 terms and carries a single scale q.
-/

noncomputable section
open Finset Polynomial
namespace SparseCounting.Wide.Cyclo

variable {R : Type*} [CommRing R] {a b q i j : ℕ}

/-- Recover q times an arbitrary polynomial of degree less than b. -/
theorem interpolate (hb : b ≤ q) (f : (Ext R q)[X]) (hf : f.natDegree < b) :
    ∑ j ∈ range b, C (eval (zeta R q^j) f) * basis q b (zeta R q) j =
      C (q : Ext R q) * f := by
  rw [f.as_sum_range_C_mul_X_pow' hf]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_X_pow, _root_.map_sum C, sum_mul,
    _root_.map_mul C, mul_assoc]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← mul_sum, interpolate_power R (mem_range.mp hi) hb, mul_left_comm]

/-- Summing all q evaluations extracts the scaled constant term. -/
theorem constant_term (f : (Ext R q)[X]) (hf : f.natDegree < q) :
    ∑ j ∈ range q, eval (zeta R q^j) f = (q : Ext R q) * f.coeff 0 := by
  have hq : 0 < q := by omega
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow' hf]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_X_pow]
  rw [sum_comm, sum_eq_single_of_mem 0 (mem_range.mpr hq)]
  · simp
  · intro i hi hne
    rw [← mul_sum, sum_powers R (Nat.pos_of_ne_zero hne) (mem_range.mp hi), mul_zero]

variable (R)

/-- Convolution tensor in coordinates, including output indices outside
the support. Each of the three factors depends on just one input index. -/
theorem tensor (hi : i < a) (hj : j < b) (hq : a + b - 1 ≤ q) (k : ℕ) :
    ∑ t ∈ range (a + b - 1),
      (zeta R q^t)^i * (zeta R q^t)^j * (basis q (a + b - 1) (zeta R q) t).coeff k =
      if k = i + j then (q : Ext R q) else 0 := by
  have hij : i + j < a + b - 1 := by omega
  have h := congrArg (fun p : (Ext R q)[X] ↦ p.coeff k) (interpolate_power R hij hq)
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow] at h
  simpa only [pow_add, mul_ite, mul_one, mul_zero] using h

theorem tensor_fin (hq : a + b - 1 ≤ q) (i : Fin a) (j : Fin b) (k : ℕ) :
    ∑ t : Fin (a + b - 1),
      (zeta R q^t.val)^i.val * (zeta R q^t.val)^j.val *
        (basis q (a + b - 1) (zeta R q) t.val).coeff k =
      if k = i.val + j.val then (q : Ext R q) else 0 := by
  exact (Fin.sum_univ_eq_sum_range (fun t ↦ (zeta R q^t)^i.val * (zeta R q^t)^j.val *
    (basis q (a + b - 1) (zeta R q) t).coeff k) _).trans (tensor R i.isLt j.isLt hq k)

/-- Every evaluation point is a unit even after change of coefficients. -/
def node (hq : 0 < q) (t : ℕ) : (Ext R q)ˣ :=
  Units.mkOfMulEqOne (zeta R q^t) ((zeta R q^t)^(q-1)) (by
    rw [← pow_succ', Nat.sub_add_cancel hq, ← pow_mul, Nat.mul_comm t q, pow_mul,
      zeta_pow R hq, one_pow])

theorem node_val (hq : 0 < q) (t : ℕ) : (node R hq t : Ext R q) = zeta R q^t := rfl

theorem node_inv (hq : 0 < q) (t : ℕ) :
    (↑(node R hq t)⁻¹ : Ext R q) = (zeta R q^t)^(q-1) := rfl

end SparseCounting.Wide.Cyclo
