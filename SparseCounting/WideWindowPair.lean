import SparseCounting.WideWindow

/-!
# Coordinate reversal for the switched child

Use finite arrays for the operands and output of polynomial multiplication.
The second output window in the telescoping calculation is the transpose
of polynomial multiplication with the shared operand reversed.
-/

noncomputable section
open Finset Polynomial
namespace SparseCounting.Wide.Window

abbrev Vec (R : Type*) (n : ℕ) := Fin n → R

variable {R : Type*} [CommRing R] {a b v n : ℕ}

open scoped Classical

def poly (u : Vec R n) := Polynomial.ofFn n u

theorem poly_add (x y : Vec R n) : poly (x+y) = poly x + poly y := by
  unfold poly
  exact map_add _ _ _

theorem poly_smul (s : R) (x : Vec R n) : poly (s • x) = s • poly x := by
  unfold poly
  exact map_smul _ _ _

theorem poly_length (hn : 0 < n) (u : Vec R n) : (poly u).natDegree < n :=
  ofFn_natDegree_lt hn u

theorem poly_read {p : R[X]} (h : p.natDegree < n) : poly (toFn n p) = p :=
  ofFn_comp_toFn_eq_id_of_natDegree_lt h

theorem poly_coeff (u : Vec R n) (i : Fin n) : (poly u).coeff i.val = u i :=
  ofFn_coeff_eq_val_of_lt u i.isLt

theorem poly_sum (u : Vec R n) : poly u = ∑ i : Fin n, C (u i) * X^i.val := by
  simp only [poly,ofFn_eq_sum_monomial,C_mul_X_pow_eq_monomial]

def mul (x : Vec R a) (y : Vec R b) : Vec R (a+b-1) := toFn _ (poly x * poly y)

theorem mul_at (x : Vec R a) (y : Vec R b) (j : Fin (a+b-1)) :
    mul x y j = ∑ i, ∑ k, if i.val + k.val = j.val then x i * y k else 0 := by
  change (poly x * poly y).coeff j.val = _
  rw [poly_sum,poly_sum,Finset.sum_mul,finsetSum_coeff]
  refine sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum,finsetSum_coeff]
  refine sum_congr rfl ?_
  intro k _
  rw [show C (x i) * X^i.val * (C (y k) * X^k.val) =
    C (x i*y k) * X^(i.val+k.val) by rw [map_mul, pow_add]; ring,
    C_mul_X_pow_eq_monomial, coeff_monomial]

def switched (u : Vec R a) (q : Vec R (a+v-1)) : Vec R v :=
  fun k ↦ (poly u * poly q).coeff (a-1+k.val)

theorem switched_at (ha : 0 < a) (u : Vec R a) (q : Vec R (a+v-1)) (k : Fin v) :
    switched u q k =
      ∑ i : Fin a, u i.rev * q ⟨i.val+k.val, by omega⟩ := by
  unfold switched
  rw [poly_sum u,Finset.sum_mul,finsetSum_coeff, ← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl ?_
  intro i _
  change ((C (u i.rev) * X^i.rev.val) * poly q).coeff _ = _
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul',ite_eq_left]
  · rw [show a-1+k.val-i.rev.val = i.val+k.val by simp only [Fin.val_rev]; omega]
    exact congrArg (u i.rev * ·) (poly_coeff q ⟨i.val+k.val,by omega⟩)
  · omega

/-- Flipping the first coordinate and interchanging the last two legs
gives ordinary polynomial multiplication as a trilinear tensor. -/
theorem switched_pair (ha : 0 < a) (u : Vec R a) (q : Vec R (a+v-1)) (w : Vec R v) :
    (∑ k, switched u q k * w k) =
      ∑ j, mul (fun i ↦ u i.rev) w j * q j := by
  simp_rw [switched_at ha,Finset.sum_mul,mul_at,Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin (a+v-1)))]
  refine sum_congr rfl ?_
  intro i _
  rw [Finset.sum_comm (s := Finset.univ (α := Fin (a+v-1)))]
  refine sum_congr rfl ?_
  intro k _
  let r : Fin (a+v-1) := ⟨i.val+k.val, by omega⟩
  simp only [show ∀ j : Fin (a+v-1), i.val+k.val = j.val ↔ r = j from
    fun j ↦ (show r.val = j.val ↔ r = j from Fin.ext_iff.symm), ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  change u i.rev * q r * w k = _
  ring

end SparseCounting.Wide.Window
