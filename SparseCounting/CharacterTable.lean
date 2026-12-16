import Mathlib.Algebra.Group.AddChar
import SparseCounting.FieldRank

/-!
# Full character tables and extension of scalars

The characters are multiplicative in the values and additive in their
argument. Distinct columns of a square character matrix exhaust the
characters, by linear independence over the field in question.
-/

noncomputable section
open Matrix
namespace SparseCounting
namespace Fourier

variable {α β K L : Type} [Fintype α] [Fintype β] [AddCommGroup α] [Field K] [Field L]

structure IsCharacterTable (F : Matrix α β K) : Prop where
  square : Fintype.card β = Fintype.card α
  invertible : (Fintype.card α : K) ≠ 0
  columns : ∃ χ : β ≃ AddChar α K, ∀ x y, F x y = χ y x

theorem all_characters (f : β → AddChar α K) (hi : Function.Injective f)
    (hc : Fintype.card β = Fintype.card α) : Function.Bijective f := by
  let e : AddChar α K ≃ (Multiplicative α →* K) := AddChar.toMonoidHomEquiv
  have hl := linearIndependent_monoidHom (Multiplicative α) K
  let _ : Finite (Multiplicative α →* K) := hl.finite
  let _ : Fintype (Multiplicative α →* K) := Fintype.ofFinite _
  let _ : Fintype (AddChar α K) := Fintype.ofEquiv _ e.symm
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi,le_antisymm (Fintype.card_le_of_injective f hi) ?_⟩
  rw [Fintype.card_congr e, hc]
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_multiplicative] using
    hl.fintype_card_le_finrank

variable {F : Matrix α β K}

theorem of_columns (hc : Fintype.card β = Fintype.card α)
    (hn : (Fintype.card α : K) ≠ 0) (hz : ∀ y, F 0 y = 1)
    (ha : ∀ x u y, F (x+u) y = F x y * F u y)
    (hi : ∀ y z, (∀ x, F x y = F x z) → y = z) : IsCharacterTable F := by
  let f (y : β) : AddChar α K := ⟨fun x ↦ F x y,hz y,fun x u ↦ ha x u y⟩
  have hin : Function.Injective f := by
    intro y z he
    exact hi y z (fun x ↦ congrArg (fun χ : AddChar α K ↦ χ x) he)
  exact ⟨hc,hn,Equiv.ofBijective f (all_characters f hin hc),fun _ _ ↦ rfl⟩

theorem IsCharacterTable.map (h : IsCharacterTable F) (φ : K →+* L) :
    IsCharacterTable (F.map φ) := by
  obtain ⟨e,he⟩ := h.columns
  refine of_columns h.square ?_ ?_ ?_ ?_
  · rw [← map_natCast φ]
    exact (map_ne_zero_iff φ φ.injective).mpr h.invertible
  · intro y
    rw [Matrix.map_apply,he,AddChar.map_zero_eq_one,map_one]
  · intro x u y
    simp only [Matrix.map_apply,he,AddChar.map_add_eq_mul,map_mul]
  · intro y z hy
    apply e.injective
    ext x
    rw [← he,← he]
    exact φ.injective (hy x)

end Fourier
end SparseCounting
