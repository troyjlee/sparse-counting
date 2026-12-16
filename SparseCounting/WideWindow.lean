import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Tactic.Ring

/-!
# The unequal-window identity for rectangular matrix multiplication

Section 4 of the ring proof, with zero-based positions. For operands of
lengths a and b, put l = a+b-1 and c = l+v. The c source products each
use a right operand of length b+1. Their first l aggregated coefficients
start the ordinary recovery, and the next v give a middle product.
No assumption on the characteristic, cardinality, or nontriviality of
the coefficient ring is needed.
-/

noncomputable section
open Finset Polynomial
namespace SparseCounting.Wide.Window

variable {R : Type*} [CommRing R] {a b c l v : ℕ}

def encode (b : ℕ) (e : R) (P : ℕ → R[X]) (Q : R[X]) (j : ℕ) : R[X] :=
  P j - X * P (j+1) + C e * (X^b * C (Q.coeff j))

def run (b : ℕ) (e : R) (U : R[X]) (P : ℕ → R[X]) (Q : R[X]) (j : ℕ) : R[X] :=
  U * encode b e P Q j

def aggregate (c : ℕ) (W : ℕ → R[X]) : R[X] := ∑ j ∈ range c, X^j * W j

theorem run_eq (b : ℕ) (e : R) (U : R[X]) (P : ℕ → R[X]) (Q : R[X]) (j : ℕ) :
    run b e U P Q j =
    U * P j - X * (U * P (j+1)) + C e * (X^b * (U * C (Q.coeff j))) := by
  unfold run encode
  ring

theorem telescope (b : ℕ) (e : R) (U : R[X]) (P : ℕ → R[X]) (Q : R[X])
    (hQ : Q.natDegree < c) :
    aggregate c (run b e U P Q) =
      U * P 0 - X^c * (U * P c) + C e * (X^b * (U * Q)) := by
  let f (j : ℕ) := X^j * (U * P j)
  have h (j : ℕ) :
      X^j * run b e U P Q j =
        (f j - f (j+1)) + (C e * (X^b * U)) * (C (Q.coeff j) * X^j) := by
    rw [run_eq]
    unfold f
    ring
  simp only [aggregate, h, sum_add_distrib, sum_range_sub', ← Finset.mul_sum,
    ← Q.as_sum_range_C_mul_X_pow' hQ]
  unfold f
  ring

theorem encoded_length {P : ℕ → R[X]} (e : R) (Q : R[X]) {j : ℕ}
    (h : (P j).natDegree < b) (h' : (P (j+1)).natDegree < b) :
    (encode b e P Q j).natDegree < b+1 := by
  apply Nat.lt_succ_of_le
  unfold encode
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_sub_le _ _).trans (max_le h.le ?_)) ?_
  · exact natDegree_mul_le.trans
      ((Nat.add_le_add_right natDegree_X_le _).trans (by omega))
  · exact natDegree_mul_le.trans (by
      rw [natDegree_C, zero_add]
      exact natDegree_mul_le.trans (by rw [natDegree_C, add_zero]; exact natDegree_X_pow_le _))

theorem product_length {U P : R[X]} (hU : U.natDegree < a) (hP : P.natDegree < b) :
    (U*P).natDegree < a+b-1 := by
  exact natDegree_mul_le.trans_lt (by omega)

/-- The low entries of the sum serve as the first product.
Each subsequent product is obtained by a subtraction and a shift. -/
def recover (c l : ℕ) (W : ℕ → R[X]) : ℕ → ℕ → R
  | 0, k => if k < l then (aggregate c W).coeff k else 0
  | j+1, k => recover c l W j (k+1) - (W j).coeff (k+1)

/-- Error independent of the parameter and of the ordinary right inputs. -/
def noise (b l : ℕ) (U Q : R[X]) : ℕ → ℕ → R
  | 0, k => if k < l then (X^b * (U*Q)).coeff k else 0
  | j+1, k => noise b l U Q j (k+1) - (X^b * (U * C (Q.coeff j))).coeff (k+1)

theorem recover_eq (b : ℕ) (e : R) (U : R[X]) (P : ℕ → R[X]) (Q : R[X])
    (hQ : Q.natDegree < c) (hP : (U * P 0).natDegree < l)
    (hl : l ≤ c) (j k : ℕ) :
    recover c l (run b e U P Q) j k =
      (U * P j).coeff k + e * noise b l U Q j k := by
  induction j generalizing k with
  | zero =>
    rw [recover, noise]
    split
    · rename_i h
      rw [telescope b e U P Q hQ, coeff_add, coeff_sub, coeff_X_pow_mul',
        ite_eq_right (by omega), sub_zero, coeff_C_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (hP.trans_le (by omega)), mul_zero, add_zero]
  | succ j ih =>
    rw [recover, noise, ih, run_eq, coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul]
    ring

theorem middle_eq (b : ℕ) (e : R) (U : R[X]) (P : ℕ → R[X]) (Q : R[X])
    (hQ : Q.natDegree < c) (hP : (U * P 0).natDegree < l)
    (k : ℕ) (hk : l+k < c) (hb : b ≤ l) :
    (aggregate c (run b e U P Q)).coeff (l+k) =
      e * (U*Q).coeff (l-b+k) := by
  rw [telescope b e U P Q hQ, coeff_add, coeff_sub,
      coeff_eq_zero_of_natDegree_lt (hP.trans_le (by omega)), coeff_X_pow_mul',
      ite_eq_right (by omega), sub_zero, zero_add, coeff_C_mul, coeff_X_pow_mul',
      ite_eq_left (by omega), show l+k-b = l-b+k by omega]

theorem dimensions (a b v : ℕ) (ha : 0 < a) :
    let l := a+b-1
    let c := l+v
    (c+1)*b + (a+v-1) = c*(b+1) ∧ (c+1)*l + v = c*(l+1) := by
  dsimp only
  constructor <;> simp only [add_mul, mul_add, one_mul, mul_one] <;> omega

end SparseCounting.Wide.Window
