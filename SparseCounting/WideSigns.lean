import SparseCounting.WideTrace

/-!
# Signs in the five-product base algorithm

Every entry of the three axis maps is a signed monomial or zero.
Consequently the truncated transforms only use the three free constants.
-/

noncomputable section
open Polynomial
namespace SparseCounting.Wide.Base
open Short

variable {R : Type*} [CommRing R] {f g : Polynomial R}

def MonoSign (f : Polynomial R) := f = 0 ∨ ∃ n : ℕ, f = X^n ∨ f = -X^n

theorem MonoSign.mul (hf : MonoSign f) (hg : MonoSign g) : MonoSign (f*g) := by
  rcases hf with rfl|⟨i,h⟩
  · exact .inl (zero_mul _)
  rcases hg with rfl|⟨j,k⟩
  · exact .inl (mul_zero _)
  refine .inr ⟨i+j,?_⟩
  rw [pow_add]
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> simp

theorem MonoSign.ready (hf : MonoSign f) {S : Set R} (i : ℕ) : Ready S (f.coeff i) := by
  rcases hf with rfl|⟨n,rfl|rfl⟩
  · rw [coeff_zero]; exact .zero
  · rw [coeff_X_pow]; split
    · exact .one
    · exact .zero
  · rw [coeff_neg,coeff_X_pow]; split
    · exact .negOne
    · rw [neg_zero]; exact .zero

theorem signed_U (p : Slot) (a : Cell) : MonoSign (U R p a) := by
  have hf : ∀ x : F, x = 0 ∨ x = 1 := by decide
  obtain ⟨i,j⟩ := a
  have ho : ∀ x : Slot, x = none ∨ (∃ a b, x = some (a,b)) := by
    rintro (_|⟨a,b⟩)
    · exact .inl rfl
    · exact .inr ⟨a,b,rfl⟩
  have h1 : MonoSign (1 : Polynomial R) := .inr ⟨0,.inl (pow_zero _).symm⟩
  have h2 : MonoSign (X : Polynomial R) := .inr ⟨1,.inl (pow_one _).symm⟩
  have h3 : MonoSign (-X : Polynomial R) := .inr ⟨1,.inr (by rw [pow_one])⟩
  have h4 : MonoSign (X^2 : Polynomial R) := .inr ⟨2,.inl rfl⟩
  have h0 : MonoSign (0 : Polynomial R) := .inl rfl
  rcases ho p with rfl|⟨a,b,rfl⟩
  · rcases hf i with rfl|rfl <;> rcases hf j with rfl|rfl <;>
      simp [U,unitAt,h1,h0]
  rcases hf i with rfl|rfl <;> rcases hf j with rfl|rfl <;>
    rcases hf a with rfl|rfl <;> rcases hf b with rfl|rfl <;>
    simp [U,unitAt,h0,h1,h2,h3,h4]

theorem signed_V (p : Slot) (a : Cell) : MonoSign (V R p a) := by
  have hf : ∀ x : F, x = 0 ∨ x = 1 := by decide
  obtain ⟨i,j⟩ := a
  have h1 : MonoSign (1 : Polynomial R) := .inr ⟨0,.inl (pow_zero _).symm⟩
  have h2 : MonoSign (X : Polynomial R) := .inr ⟨1,.inl (pow_one _).symm⟩
  have h3 : MonoSign (-X : Polynomial R) := .inr ⟨1,.inr (by rw [pow_one])⟩
  have h0 : MonoSign (0 : Polynomial R) := .inl rfl
  rcases p with _|⟨a,b⟩
  · rcases hf i with rfl|rfl <;> rcases hf j with rfl|rfl <;>
      simp [V,unitAt,h1,h0]
  rcases hf i with rfl|rfl <;> rcases hf j with rfl|rfl <;>
    rcases hf a with rfl|rfl <;> rcases hf b with rfl|rfl <;>
    simp [V,unitAt,h0,h1,h2,h3]

theorem signed_D (p a : Slot) : MonoSign (D R p a) := by
  cases p <;> simp only [D] <;> split
  · exact .inr ⟨0,.inr (by rw [pow_zero])⟩
  · exact .inr ⟨0,.inl (pow_zero _).symm⟩
  · exact .inr ⟨2,.inl rfl⟩
  · exact .inl rfl

end SparseCounting.Wide.Base
