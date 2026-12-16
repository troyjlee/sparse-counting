import SparseCounting.ShortAddress
import SparseCounting.ShortPrefix

/-!
# A dense matrix product from the two projections

Read only the chosen output representatives. The two inner sums
collapse independently to one term for each pair of labels.
-/

noncomputable section
open Finset
namespace SparseCounting.Short.Packing

variable {R : Type*} [CommRing R] {m r c : ℕ} (L : Packing m r c)

def product (A : Matrix (Edge L) (Middle r) R) (B : Matrix (Middle r) (Edge L) R) :
    Matrix (Edge L) (Edge L) R :=
  let S := prefixProduct (L.dataA A) (L.dataB B)
  Matrix.of fun i j ↦ S (outKey i.1.val j.1.val (L.addr (i.1,j.2)) (L.addr (j.1,i.2)))

theorem product_eq (A : Matrix (Edge L) (Middle r) R) (B : Matrix (Middle r) (Edge L) R) :
    L.product A B = A * B := by
  ext i j
  rw [product, Matrix.of_apply, prefixProduct_eq, contract _ _ _ _ (L.addr_spec (i.1,j.2)).1
    (L.addr_spec (j.1,i.2)).1,
    Matrix.mul_apply, Fintype.sum_prod_type]
  let f (a b : Vec r) := A i (a,b) * B (a,b) j
  rw [← compress (L.inside _ i.1.property) (fun a ↦ ∑ b, f a b)]
  apply sum_congr rfl
  intro k hk
  rw [← compress (L.inside _ j.1.property) (f (label L.inner k))]
  by_cases he : rep L.inner (holes i.1.val) (label L.inner k) = k
  · rw [ite_eq_left he]
    apply sum_congr rfl
    intro p hp
    rw [L.at_A A i (L.addr_spec (j.1,i.2)).2 hk, L.at_B B j (L.addr_spec (i.1,j.2)).2 hp,
      ite_eq_left he, mul_ite, mul_zero]
  · rw [ite_eq_right he]
    apply sum_eq_zero
    intro p _
    rw [L.at_A A i (L.addr_spec (j.1,i.2)).2 hk, ite_eq_right he, zero_mul]

end SparseCounting.Short.Packing
