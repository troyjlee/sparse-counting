import SparseCounting.RankUpper

/-!
# Encoding a sum of local exponents as an intersection

For coordinate i make one block per possible column symbol b. The
column activates exactly one block. The row fills the first e(xᵢ,b)
positions of each block. The overlap is the required integer sum.
-/

noncomputable section
open Finset
namespace SparseCounting
variable {α β : Type} [Fintype β] {n m : ℕ}

theorem overlap_reindex {I : Type} [Fintype I] (e : Fin n ≃ I) (x y : I → Bool) :
    overlap (x ∘ e) (y ∘ e) = ∑ i, if x i && y i then 1 else 0 := by
  rw [overlap,ones,card_filter]
  exact Equiv.sum_comp e (fun i ↦ if x i && y i then 1 else 0)

theorem exponent_code (d : α → β → ℕ) (hd : ∀ a b, d a b ≤ m) (n : ℕ) :
    ∃ (u : (Fin n → α) → Bits (n * (Fintype.card β * m)))
      (v : (Fin n → β) → Bits (n * (Fintype.card β * m))),
      ∀ x y, overlap (u x) (v y) = ∑ i, d (x i) (y i) := by
  classical
  let I := Fin n × β × Fin m
  let e : Fin (n * (Fintype.card β * m)) ≃ I :=
    Fintype.equivOfCardEq (by simp [I])
  let U (x : Fin n → α) (t : I) := decide (t.2.2.val < d (x t.1) t.2.1)
  let V (y : Fin n → β) (t : I) := decide (t.2.1 = y t.1)
  refine ⟨fun x ↦ U x ∘ e,fun y ↦ V y ∘ e,?_⟩
  intro x y
  rw [overlap_reindex]
  unfold I
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro i _
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (y i)]
  · simp only [U,V,decide_true,Bool.and_true,decide_eq_true_eq]
    rw [← card_filter,Fin.card_filter_val_lt,min_eq_right (hd _ _)]
  · intro b hb
    simp [V,hb]

end SparseCounting
