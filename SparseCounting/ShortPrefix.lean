import SparseCounting.ShortDegree

/-!
# Truncated coefficient arrays over a commutative ring

Only coefficients through degree 4m can affect the answer. Use
triangular convolution for every multiplication, discarding the
higher coordinates immediately.
-/

noncomputable section
open Finset Polynomial
namespace SparseCounting.Short

abbrev Front (R : Type*) (d : ℕ) := Fin (d+1) → R

variable {R : Type*} [CommRing R]

def takeCoeffs (d : ℕ) (p : Polynomial R) : Front R d := fun i ↦ p.coeff i.val

variable {d m : ℕ}

def convolution (x y : Front R d) : Front R d := fun t ↦
  ∑ i : Fin (t.val+1), x ⟨i.val, by omega⟩ * y ⟨t.val-i.val, by omega⟩

theorem convolution_eq (p q : Polynomial R) :
    convolution (takeCoeffs d p) (takeCoeffs d q) = takeCoeffs d (p*q) := by
  funext t
  simp only [convolution, takeCoeffs, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ p.coeff i * q.coeff j),
    ← Fin.sum_univ_eq_sum_range]

theorem take_sum {ι : Type} [Fintype ι] (f : ι → Polynomial R) :
    takeCoeffs d (∑ a, f a) = ∑ a, takeCoeffs d (f a) := by
  funext t
  simp only [takeCoeffs,finsetSum_coeff,Finset.sum_apply]

theorem convolution_ops (d : ℕ) :
    (∑ t : Fin (d+1), 2 * Fintype.card (Fin (t.val+1))) ≤ 2*(d+1)^2 := by
  refine (sum_le_sum (g := fun _ ↦ 2*(d+1)) (fun i _ ↦ ?_)).trans_eq ?_
  · rw [Fintype.card_fin]
    omega
  · rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    ring

variable {α β : Type} [Fintype α] (W : β → α → Polynomial R)

def mapCoeffs (d : ℕ) : (n : ℕ) → (Word n α → Front R d) → Word n β → Front R d
  | 0, f => fun _ ↦ f Fin.elim0
  | n+1, f =>
    let tab := fun a ↦ mapCoeffs d n (fun x ↦ f (Fin.cons a x))
    fun z ↦ ∑ a, convolution (takeCoeffs d (W (z 0) a)) (tab a (fun i ↦ z i.succ))

theorem mapCoeffs_eq (f : Word m α → Polynomial R) :
    mapCoeffs W d m (fun x ↦ takeCoeffs d (f x)) = fun z ↦ takeCoeffs d (sweep W m f z) := by
  induction m with
  | zero => rfl
  | succ n ih =>
    funext z
    rw [mapCoeffs,sweep,take_sum]
    apply sum_congr rfl
    intro a _
    dsimp only
    rw [ih (fun x ↦ f (Fin.cons a x)), convolution_eq]

def prefixProduct (A B : Buffer R m) :=
  let d := 4*m
  let u := mapCoeffs (left R) d m (fun a ↦ takeCoeffs d (C (A a)))
  let v := mapCoeffs (right R) d m (fun b ↦ takeCoeffs d (C (B b)))
  let w := mapCoeffs (post R) d m (fun p ↦ convolution (u p) (v p))
  fun z ↦ w z (Fin.last d)

theorem prefixProduct_eq (A B : Buffer R m) : prefixProduct A B = sparse A B := by
  unfold prefixProduct
  dsimp only
  rw [mapCoeffs_eq (left R) (fun a ↦ C (A a)), mapCoeffs_eq (right R) (fun b ↦ C (B b))]
  simp only [convolution_eq]
  rw [mapCoeffs_eq (post R) (fun p ↦ sweep (left R) m (fun a ↦ C (A a)) p *
    sweep (right R) m (fun b ↦ C (B b)) p)]
  rfl

end SparseCounting.Short
