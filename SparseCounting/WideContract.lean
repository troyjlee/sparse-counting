import SparseCounting.WideNet
import SparseCounting.WideCycloOperations

/-!
# Composition and tensoring of scaled substitutions

Each of the three integral kernels is executable in either direction.
The cost parameter is per source entry and the dimensions can only
decrease. Scales multiply and per-entry costs add.
-/

noncomputable section
namespace SparseCounting.Wide.Net
open Cyclo Finset
variable {R : Type*} [CommRing R] {T U V W : Net} {r g h : R} {P Q : ℕ}

structure Map (r : R) (T U : Net) (g : R) (P : ℕ) where
  A : T.X → U.X → R
  B : T.Y → U.Y → R
  D : T.Z → U.Z → R
  eqn : ∀ i j k, T.sub A B D i j k = g * U.coeff R i j k
  cx : BiCost r A (Fintype.card T.X * P)
  cy : BiCost r B (Fintype.card T.Y * P)
  cz : BiCost r D (Fintype.card T.Z * P)
  hx : Fintype.card U.X ≤ Fintype.card T.X
  hy : Fintype.card U.Y ≤ Fintype.card T.Y
  hz : Fintype.card U.Z ≤ Fintype.card T.Z

namespace Map

def weaken (f : Map r T U g P) (hp : P ≤ Q) : Map r T U g Q where
  A := f.A
  B := f.B
  D := f.D
  eqn := f.eqn
  cx := f.cx.weaken (Nat.mul_le_mul_left _ hp)
  cy := f.cy.weaken (Nat.mul_le_mul_left _ hp)
  cz := f.cz.weaken (Nat.mul_le_mul_left _ hp)
  hx := f.hx
  hy := f.hy
  hz := f.hz

def comp (f : Map r T U g P) (l : Map r U V h Q) :
    Map r T V (g*h) (P+Q) where
  A i j := ∑ k, f.A i k * l.A k j
  B i j := ∑ k, f.B i k * l.B k j
  D i j := ∑ k, f.D i k * l.D k j
  eqn i j k := by
    refine (all_inputs f.eqn (fun t ↦ l.A t i) (fun t ↦ l.B t j) (fun t ↦ l.D t k)).trans ?_
    rw [mul_assoc,← l.eqn]; rfl
  cx := (f.cx.comp l.cx).weaken (by
    rw [mul_add]; exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right Q f.hx))
  cy := (f.cy.comp l.cy).weaken (by
    rw [mul_add]; exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right Q f.hy))
  cz := (f.cz.comp l.cz).weaken (by
    rw [mul_add]; exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right Q f.hz))
  hx := l.hx.trans f.hx
  hy := l.hy.trans f.hy
  hz := l.hz.trans f.hz

theorem prod_bound {i j : ℕ} (h : i ≤ j) (k P Q : ℕ) :
    i*(k*Q)+k*(j*P) ≤ j*k*(P+Q) :=
  (Nat.add_le_add (Nat.mul_le_mul_right _ h) le_rfl).trans_eq (by ring)

def prod (f : Map r T U g P) (l : Map r V W h Q) :
    Map r (T.prod V) (U.prod W) (g*h) (P+Q) where
  A i j := f.A i.1 j.1 * l.A i.2 j.2
  B i j := f.B i.1 j.1 * l.B i.2 j.2
  D i j := f.D i.1 j.1 * l.D i.2 j.2
  eqn i j k := by
    rw [split_coeff,mul_mul_mul_comm,← f.eqn,← l.eqn]
    exact split_eval (T := T) (U := V)
      (fun t ↦ f.A t i.1) (fun t ↦ f.B t j.1) (fun t ↦ f.D t k.1)
      (fun t ↦ l.A t i.2) (fun t ↦ l.B t j.2) (fun t ↦ l.D t k.2)
  cx := (f.cx.prod l.cx).weaken (by
    rw [Fintype.card_prod]; exact prod_bound f.hx _ _ _)
  cy := (f.cy.prod l.cy).weaken (by
    rw [Fintype.card_prod]; exact prod_bound f.hy _ _ _)
  cz := (f.cz.prod l.cz).weaken (by
    rw [Fintype.card_prod]; exact prod_bound f.hz _ _ _)
  hx := by rw [Fintype.card_prod,Fintype.card_prod]; exact Nat.mul_le_mul f.hx l.hx
  hy := by rw [Fintype.card_prod,Fintype.card_prod]; exact Nat.mul_le_mul f.hy l.hy
  hz := by rw [Fintype.card_prod,Fintype.card_prod]; exact Nat.mul_le_mul f.hz l.hz

end Map
end SparseCounting.Wide.Net
