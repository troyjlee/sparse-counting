import SparseCounting.WideCycloBiCost

/-!
# Costs of all three cyclotomic legs

The source index counts q choices of the common phase and r^κ grid points.
Every transform, in either direction, costs this dimension times a fixed
polynomial in q, r and κ. In particular there is no constant-factor padding
on each digit. The shared coordinate can use any subset of the label box.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Cyclo

variable (A : Type*) [CommRing A] {κ q r a B T : ℕ}

theorem weight_cost (hq : 0 < q) (ha : a ≤ r) :
    BiCost (zeta A q)
      (fun (u : Fin κ → Fin r) (i : Fin κ → Fin a) ↦ weight A q u i)
      (axisCost κ r (coeffCost q)) := by
  let F : Axes κ (Fin r) (Fin a) (Ext A q) :=
    fun _ t i ↦ (zeta A q^t.val)^i.val
  refine BiCost.axes F (by simp) (by simpa using ha) (fun hz _ t i ↦ ?_)
  dsimp [F]
  rw [← pow_mul]
  exact (build_periodic_pow hz hq (zeta_pow A hq) _).weaken (by unfold coeffCost; omega)

theorem decoder_cost (hq : B+T-1 ≤ q) (hB : 0 < B) (b : Fin κ → Fin B) :
    BiCost (zeta A q)
      (fun (u : Fin κ → Fin (B+T-1)) (k : Fin κ → Fin T) ↦ decoder A q u b k)
      (axisCost κ (B+T-1) (coeffCost q)) := by
  let F : Axes κ (Fin (B+T-1)) (Fin T) (Ext A q) :=
    fun j t k ↦ (basis q (B+T-1) (zeta A q) t.val).coeff ((b j).val + k.val)
  refine BiCost.axes F (by simp) (by rw [Fintype.card_fin]; omega) (fun hz j t k ↦ ?_)
  exact basis_build hz hq t.isLt (by have := (b j).isLt; omega)

/-- Decoder for the entire root product before any separation. -/
theorem root_cost (hq : r ≤ q) :
    BiCost (zeta A q)
      (fun (u : Fin κ → Fin r) (k : Fin κ → Fin r) ↦
        ∏ j, (basis q r (zeta A q) (u j).val).coeff (k j).val)
      (axisCost κ r (coeffCost q)) := by
  let F : Axes κ (Fin r) (Fin r) (Ext A q) :=
    fun _ t k ↦ (basis q r (zeta A q) t.val).coeff k.val
  exact BiCost.axes F (by simp) (by simp) (fun hz _ t k ↦ basis_build hz hq t.isLt k.isLt)

/-- Cost per coordinate of the full source. -/
def legFactor (q κ r : ℕ) := κ * (r * (coeffCost q + 2)) + q + 2
def legCost (q κ r : ℕ) := q * r^κ * legFactor q κ r

private theorem charged_cost {J : Type*} [Fintype J] (hJ : Fintype.card J ≤ r^κ)
    {K : (Fin κ → Fin r) → J → Ext A q}
    (h : BiCost (zeta A q) K (axisCost κ r (coeffCost q)))
    (w : Fin q → J → Ext A q)
    (hw : ∀ {S : Set (Ext A q)}, Ready S (zeta A q) → ∀ t j, Builds S {w t j} q) :
    BiCost (zeta A q) (fun (s : Fin q × (Fin κ → Fin r)) j ↦ w s.1 j * K s.2 j)
      (legCost q κ r) := by
  have hg := BiCost.stack (fun (t : Fin q) u j ↦ w t j * K u j)
    (fun t ↦ h.columns (w t) (fun hz ↦ hw hz t))
  refine hg.weaken ?_
  rw [Fintype.card_fin]
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ hJ) _)) (Nat.mul_le_mul_right _ hJ)).trans_eq ?_
  unfold axisCost legCost legFactor
  ring

theorem shared_cost (hq : 0 < q) (hT : 0 < T) :
    BiCost (zeta A q)
      (fun (s : Source q κ B T) (i : Fin κ → Fin B) ↦ shared A s.1 s.2 i)
      (legCost q κ (B+T-1)) := by
  have hr : B ≤ B+T-1 := by omega
  refine charged_cost A (by simp; exact Nat.pow_le_pow_left hr _) (weight_cost A hq hr)
    (fun t i ↦ (zeta A q^t.val)^sharedExp i) (fun hz t i ↦ ?_)
  rw [← pow_mul]
  exact build_periodic_pow hz hq (zeta_pow A hq) _

theorem shared_label_cost {D : Type*} [Fintype D] (e : D ↪ (Fin κ → Fin B))
    (hq : 0 < q) (hT : 0 < T) :
    BiCost (zeta A q) (fun (s : Source q κ B T) (i : D) ↦ shared A s.1 s.2 (e i))
      (legCost q κ (B+T-1)) :=
  (shared_cost A hq hT).restrict e

theorem second_cost (hq : 0 < q) (hB : 0 < B) (b : Fin κ → Fin B) :
    BiCost (zeta A q)
      (fun (s : Source q κ B T) (j : Fin κ → Fin T) ↦ second A s.1 s.2 b j)
      (legCost q κ (B+T-1)) := by
  have hr : T ≤ B+T-1 := by omega
  refine charged_cost A (by simp; exact Nat.pow_le_pow_left hr _) (weight_cost A hq hr)
    (fun t j ↦ (zeta A q^t.val)^secondExp b j) (fun hz t j ↦ ?_)
  rw [← pow_mul]
  exact build_periodic_pow hz hq (zeta_pow A hq) _

theorem third_cost (horder : 0 < q) (hq : B+T-1 ≤ q) (hB : 0 < B)
    (b : Fin κ → Fin B) :
    BiCost (zeta A q)
      (fun (s : Source q κ B T) (k : Fin κ → Fin T) ↦ third A s.1 s.2 b k)
      (legCost q κ (B+T-1)) := by
  have hr : T ≤ B+T-1 := by omega
  refine charged_cost A (by simp; exact Nat.pow_le_pow_left hr _) (decoder_cost A hq hB b)
    (fun t k ↦ ((zeta A q^t.val)^(q-1))^thirdExp b k) (fun hz t k ↦ ?_)
  rw [← pow_mul, ← pow_mul]
  exact build_periodic_pow hz horder (zeta_pow A horder) _

end SparseCounting.Wide.Cyclo
