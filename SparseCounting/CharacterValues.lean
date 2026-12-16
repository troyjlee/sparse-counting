import SparseCounting.FourierPowers
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# The alphabet and the column group of a full character table
-/

noncomputable section
open Matrix
namespace SparseCounting
namespace Fourier
variable {α β K : Type} [Fintype α] [Fintype β] [AddCommGroup α] [Field K]
  {T : Matrix α β K}

theorem IsCharacterTable.entry_pow (h : IsCharacterTable T) (x : α) (y : β) :
    T x y ^ Fintype.card α = 1 := by
  obtain ⟨e,he⟩ := h.columns
  rw [he,← AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero,AddChar.map_zero_eq_one]

theorem IsCharacterTable.alphabet (h : IsCharacterTable T) :
    ∃ ζ : K, ζ^Fintype.card α = 1 ∧ ∀ x y, ∃ j : ℕ, T x y = ζ^j := by
  let _ : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := rootsOfUnity (Fintype.card α) K)
  refine ⟨g.val.val,(mem_rootsOfUnity' _ _).mp g.property,?_⟩
  intro x y
  obtain ⟨j,hj⟩ := hg (rootsOfUnity.mkOfPowEq (T x y) (h.entry_pow x y))
  dsimp only at hj
  refine ⟨j,?_⟩
  rw [← rootsOfUnity.coe_pow,hj,rootsOfUnity.coe_mkOfPowEq]

theorem IsCharacterTable.column_group (h : IsCharacterTable T) :
    ∃ _ : AddCommGroup β, IsBicharacter T := by
  obtain ⟨e,he⟩ := h.columns
  let _ : AddCommGroup β := e.addCommGroup
  refine ⟨inferInstance,?_,?_,?_⟩
  · intro x y h0
    have ht := h.entry_pow x y
    rw [h0,zero_pow Fintype.card_ne_zero] at ht
    exact zero_ne_one ht
  · intro x u y
    rw [he,he,he,AddChar.map_add_eq_mul]
  · intro x y v
    rw [he,he,he,Equiv.add_def e,e.apply_symm_apply,AddChar.add_apply]

end Fourier
end SparseCounting
