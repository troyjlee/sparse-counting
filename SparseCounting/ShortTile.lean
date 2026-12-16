import SparseCounting.ShortBlock

/-!
# Tiling arbitrary matrices

Embed both outside indices into identical batches of dense blocks.
Padding on the short axis is zero on both sides, also at width zero.
-/

noncomputable section
open Finset
namespace SparseCounting.Short

variable {α : Type*} {β : Type*} [Fintype α] [Fintype β]

/-- Match two finite enumerations in order. -/
def place (hc : Fintype.card α ≤ Fintype.card β) : α ↪ β where
  toFun x := (Fintype.equivFin β).symm (Fin.castLE hc (Fintype.equivFin α x))
  inj' := by
    intro x y he
    have h := (Fintype.equivFin β).symm.injective he
    exact (Fintype.equivFin α).injective (Fin.ext (congrArg (@Fin.val (Fintype.card β)) h))

variable {R : Type*} [CommRing R]

def pad (e : α ↪ β) (f : α → R) := Function.extend e f (fun _ ↦ (0:R))

theorem padded_dot (e : α ↪ β) (f g : α → R) :
    (∑ x, pad e f x * pad e g x) = ∑ i, f i * g i := by
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro i hi
    rw [pad, Function.extend_apply' _ _ _ hi, zero_mul]
  · intro i
    simp only [pad,e.injective.extend_apply]

variable {h m r c q : ℕ} {ι : Type*} [Fintype ι]
  (L : Packing m r c) (e : Fin h ↪ Fin q × Edge L) (b : ι ↪ Middle r)

def tileA (A : Matrix (Fin h) ι R) (i : Fin q) : Matrix (Edge L) (Middle r) R :=
  Matrix.of fun x ↦ pad b (fun k ↦ pad e (fun t ↦ A t k) (i,x))

def tileB (B : Matrix ι (Fin h) R) (j : Fin q) : Matrix (Middle r) (Edge L) R :=
  Matrix.of fun k y ↦ pad b (fun t ↦ pad e (fun u ↦ B t u) (j,y)) k

def tiled (A : Matrix (Fin h) ι R) (B : Matrix ι (Fin h) R) :
    Matrix (Fin h) (Fin h) R :=
  let table := fun i j ↦ L.product (tileA L e b A i) (tileB L e b B j)
  Matrix.of fun x y ↦ table (e x).1 (e y).1 (e x).2 (e y).2

theorem tiled_eq (A : Matrix (Fin h) ι R) (B : Matrix ι (Fin h) R) :
    tiled L e b A B = A * B := by
  ext x y
  simp only [tiled, Matrix.of_apply, Packing.product_eq, Matrix.mul_apply, tileA, tileB,
    Prod.mk.eta]
  rw [padded_dot]
  simp only [pad,e.injective.extend_apply]

end SparseCounting.Short
