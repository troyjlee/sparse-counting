import SparseCounting.WideCycloOperations
import SparseCounting.WideCycloMaps

/-!
# Combining a separator with a tensor power on a full alphabet

The smaller label set embeds in the full words. Apply its digit transform
first. The resulting arrays can be padded with zeros and transformed by
the window on all m axes. The transpose uses the same cost bound.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Cyclo

variable {A D E I J U : Type*} [CommRing A]
  [Fintype D] [Fintype E] [Fintype I] [Fintype J] [Fintype U]
  {z : A} {m q L κ r w : ℕ}

def rotate (D I : Type*) (q : ℕ) : ((D × Fin q) × I) ↪ ((Fin q × I) × D) where
  toFun s := ((s.1.2, s.2), s.1.1)
  inj' := by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨⟨h.2, h.1.1⟩, h.1.2⟩

def rowFactor (q κ r m L w : ℕ) := legFactor q κ r + 1 + m * (L * (w+2))

private theorem row_budget (hq : 0 < q) {h : ℕ} (hh : h ≤ L^m) :
    h * legCost q κ r + (q * r^κ) * (q * axisCost m L w + L^m * q) ≤
      (q * r^κ * q * L^m) * rowFactor q κ r m L w := by
  have hu : h ≤ q * L^m := hh.trans (Nat.le_mul_of_pos_left _ hq)
  refine (Nat.add_le_add_right (Nat.mul_le_mul_right (legCost q κ r) hu) _).trans_eq ?_
  unfold legCost axisCost rowFactor
  ring

/-- Varying digit kernels followed by a power of a window kernel, including
all q evaluations of the window and all phase choices on the digits. -/
theorem mixed_cost (hq : 0 < q) (hD : Fintype.card D = q * r^κ)
    (hI : Fintype.card I = L) (hJ : Fintype.card J = L)
    (K : Fin q → I → J → A) (F : U → D → E → A)
    (e : U ↪ (Fin m → J))
    (hK : ∀ {S : Set A}, Ready S z → ∀ t i j, Builds S {K t i j} w)
    (hF : ∀ a, BiCost z (F a) (legCost q κ r)) :
    BiCost z
      (fun (s : (D × Fin q) × (Fin m → I)) (x : U × E) ↦
        (∏ p, K s.1.2 (s.2 p) (e x.1 p)) * F x.1 s.1.1 x.2)
      (Fintype.card ((D × Fin q) × (Fin m → I)) * rowFactor q κ r m L w) := by
  let P (t : Fin q) (i : Fin m → I) (j : Fin m → J) := ∏ p, K t (i p) (j p)
  have hp (t : Fin q) : BiCost z (P t) (axisCost m L w) :=
    BiCost.axes (fun _ ↦ K t) hI.le hJ.le (fun hz _ i j ↦ hK hz t i j)
  have hc := (BiCost.stack P hp).restrict e
  have hh := BiCost.mix (fun _ : D ↦ fun (s : Fin q × (Fin m → I)) a ↦ P s.1 s.2 (e a))
    F (fun _ ↦ hc) hF
  refine (hh.reindex (rotate D _ q) (Function.Embedding.refl _)).weaken ?_
  have hu := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_fun, Fintype.card_fin, hJ] at hu
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, hD, hI, hJ]
  exact row_budget hq hu

/-- The shared leg is repeated over all evaluations of the window. -/
theorem repeated_cost {X : Type*} [Fintype X] [DecidableEq X] {Y : Type*} [Fintype Y]
    (hq : 0 < q) (hD : Fintype.card D = q * r^κ) (hU : Fintype.card U ≤ r^κ)
    (F : D → U → A) (hF : BiCost z F (legCost q κ r)) (arr : U → Y ≃ X) :
    BiCost z (fun (s : (D × Fin q) × X) (x : U × Y) ↦
      F s.1.1 x.1 * (if s.2 = arr x.1 x.2 then (1 : A) else 0))
      (Fintype.card ((D × Fin q) × X) * rowFactor q κ r m L w) := by
  let e : U × Y ↪ U × X := {
    toFun := fun p ↦ (p.1, arr p.1 p.2)
    inj' := by
      rintro ⟨u,x⟩ ⟨v,y⟩ h
      obtain ⟨rfl, he⟩ := Prod.mk.inj h
      exact Prod.ext rfl ((arr u).injective he) }
  have hs := (BiCost.stack (fun _ : Fin q ↦ F) (fun _ ↦ hF)).reindex
    (Equiv.prodComm D (Fin q)).toEmbedding (Function.Embedding.refl U)
  refine ((hs.prod (BiCost.identity z X)).restrict e).weaken ?_
  simp only [Fintype.card_prod, Fintype.card_fin, hD, mul_zero, zero_add]
  have hu := hU.trans (Nat.le_mul_of_pos_left _ hq)
  refine (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right q hu) _)).trans ?_
  have hf : legFactor q κ r + 1 ≤ rowFactor q κ r m L w := Nat.le_add_right _ _
  refine le_trans ?_ (Nat.mul_le_mul_left _ hf)
  unfold legCost
  exact le_of_eq (by ring)

end SparseCounting.Wide.Cyclo
