import SparseCounting.WideWindowStep
import SparseCounting.WideCycloTransform

/-!
# Common evaluation parameter across the tensor factors

After the three substitutions the degree is at most one per factor.
The complete product therefore requires just one sum over q roots.
The scale is q regardless of the number of factors.
-/

noncomputable section
open Finset Polynomial
namespace SparseCounting.Wide.Window
open Cyclo

variable {R : Type*} [CommRing R] {m q a b v : ℕ}

theorem affine_power (hm : m < q) (x y : Fin m → Ext R q) :
    (∑ t ∈ range q, ∏ j, (x j + zeta R q^t * y j)) = (q : Ext R q) * ∏ j, x j := by
  let f (j : Fin m) := C (x j) + X * C (y j)
  have hf (j : Fin m) : (f j).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_))
    · rw [natDegree_C]
      exact Nat.zero_le _
    · rw [natDegree_C,add_zero]
      exact natDegree_X_le
  have h : (∏ j, f j).natDegree < q := by
    refine ((natDegree_prod_le _ _).trans (sum_le_sum (fun j _ ↦ hf j))).trans_lt ?_
    simpa using hm
  have hc := Cyclo.constant_term _ h
  simpa only [coeff_zero_eq_eval_zero,eval_prod,f,eval_add,eval_mul,eval_C,eval_X,
    zero_mul,add_zero] using hc

/-- Every product of m coordinate evaluations of the target tensor
is recovered with one common parameter. The functionals may be
chosen independently for each factor, including coordinate projections. -/
theorem powered (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) (hm : m < q)
    (u : Fin m → Vec (Ext R q) a) (x : Fin m → Inputs (Ext R q) a b v)
    (w : Fin m → Outputs (Ext R q) a b v →ₗ[Ext R q] Ext R q) :
    (∑ t ∈ range q, ∏ j,
      w j (dec (↑(node R (Nat.zero_lt_of_lt hm) t)⁻¹ : Ext R q)
        (source (u j) (enc (zeta R q^t) (x j))))) =
      (q : Ext R q) * ∏ j, w j (target (u j) (x j)) := by
  have he (t : ℕ) : (↑(node R (Nat.zero_lt_of_lt hm) t)⁻¹ : Ext R q) * zeta R q^t = 1 :=
    Units.inv_mul (node R (Nat.zero_lt_of_lt hm) t)
  simp_rw [degeneration ha hb hv (he _),_root_.map_add,_root_.map_smul,smul_eq_mul]
  exact affine_power hm (fun j ↦ w j (target (u j) (x j)))
    (fun j ↦ w j (residual (u j) (x j)))

end SparseCounting.Wide.Window
