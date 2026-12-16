import SparseCounting.ExpansionTime

/-!
# A short rectangular product for masked Hamming thresholds

Each index uses a subset of a monomial's own support. Its complement
contributes to the database factor. Every column aggregates one group,
so a product returns all query-group answers for one batch.
-/

noncomputable section
open Finset
namespace SparseCounting.Nearest

abbrev K := ZMod 2
variable {d g h e : ℕ}

def difference (x y : Bits d) : Bits d := fun i ↦ xor (x i) (y i)
def distance (x y : Bits d) := weight (difference x y)

theorem distance_val (x y : Bits d) :
    (distance x y).val = #{i | x i ≠ y i} := by
  change #{i | difference x y i = true} = _
  apply congrArg Finset.card
  ext i
  cases hx : x i <;> cases hy : y i <;> simp [difference, hx, hy]

def threshold (t j : Fin (d+1)) : K := if j ≤ t then 1 else 0

theorem bit_xor (a b : Bool) : bit K (xor a b) = bit K a + bit K b := by
  cases a <;> cases b <;> decide

variable (P : Table d K)

abbrev Feature := Σ i : Fin P.size, ↥(P.vars i).powerset

theorem feature_bound (hd : P.DegreeLE e) :
    Fintype.card (Feature P) ≤ P.size * 2^e := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe, card_powerset]
  exact (sum_le_sum (s := univ) fun i _ ↦ Nat.pow_le_pow_right
    (by decide : 0 < 2) (hd i)).trans_eq (by simp)

def left (t : Fin (d+1)) (x : Bits d) (s : Feature P) : K :=
  threshold t (P.label s.1) * P.coeff s.1 * ∏ i ∈ s.2.val, bit K (x i)

def right (s : Feature P) (y : Bits d) : K :=
  ∏ i ∈ P.vars s.1 \ s.2.val, bit K (y i)

theorem separated (t : Fin (d+1)) (x y : Bits d) :
    ∑ s, left P t x s * right P s y = P.read (threshold t) (difference x y) := by
  rw [Fintype.sum_sigma, Table.read_eq_sum]
  apply sum_congr rfl
  intro i _
  simp only [Table.term, difference, bit_xor, prod_add, mul_sum, left, right, mul_assoc]
  exact Finset.sum_attach (P.vars i).powerset (fun s ↦ threshold t (P.label i) *
    (P.coeff i * ((∏ j ∈ s, bit K (x j)) * ∏ j ∈ P.vars i \ s, bit K (y j))))

abbrev Mask (g : ℕ) := Fin g → K

def sketch (ξ : Mask g) (v : Fin g → K) := ∑ j, ξ j * v j

def product (t : Fin (d+1)) (X : Fin h → Bits d) (Y : Fin h → Fin g → Bits d)
    (ξ : Mask g) : Matrix (Fin h) (Fin h) K :=
  (Matrix.of fun i s ↦ left P t (X i) s) *
    (Matrix.of fun s b ↦ sketch ξ (fun j ↦ right P s (Y b j)))

theorem product_apply (t : Fin (d+1)) (X : Fin h → Bits d) (Y : Fin h → Fin g → Bits d)
    (ξ : Mask g) (i b : Fin h) :
    product P t X Y ξ i b =
      sketch ξ (fun j ↦ P.read (threshold t) (difference (X i) (Y b j))) := by
  simp only [product, Matrix.mul_apply, Matrix.of_apply, sketch, ← separated, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

end SparseCounting.Nearest
