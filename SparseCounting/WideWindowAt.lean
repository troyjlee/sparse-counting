import SparseCounting.WideWindowTree

/-!
# Products and sums over the actual nodes of a subtree

The incoming mass r multiplies all reaches measured in the subtree.
For a merge we descend with mass r times the local child probability.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window.Family

variable {X : Type} {A : Type*} [CommMonoid A]
variable (r : ℚ) (f : X → ℚ → A) (c : X → ℚ → ℕ) (P : X → ℚ → Prop)

def prodAt (u : Family X) := ∏ j : u.Index, f (u.value j) (r * u.weight j)
def sumAt (u : Family X) := ∑ j : u.Index, c (u.value j) (r * u.weight j)
def everyAt (u : Family X) := ∀ j : u.Index, P (u.value j) (r * u.weight j)

theorem prod_emptyAt : (empty X).prodAt r f = 1 := by
  change ∏ j : Empty, f j.elim (r*j.elim) = _
  simp

theorem sum_emptyAt : (empty X).sumAt r c = 0 := by
  change ∑ j : Empty, c j.elim (r*j.elim) = _
  simp

theorem prod_singletonAt (a : X) : (singleton a).prodAt r f = f a r := by
  change ∏ _ : Unit, f a (r*1) = _
  simp

theorem prod_prependAt (a : X) (x : Family X) :
    (prepend a x).prodAt r f = f a r * x.prodAt r f := by
  change ∏ i : Option x.Index, f (i.elim a x.value) (r*i.elim 1 x.weight) = _
  simp [Fintype.prod_option,prodAt]

theorem sum_prependAt (a : X) (x : Family X) :
    (prepend a x).sumAt r c = c a r + x.sumAt r c := by
  change ∑ i : Option x.Index, c (i.elim a x.value) (r*i.elim 1 x.weight) = _
  simp [Fintype.sum_option,sumAt]

theorem prod_mergeAt (e : Step) (x y : Family X) :
    (merge e x y).prodAt r f =
      ∏ i : e.Index, (e.select x y i).prodAt (r*e.prob i) f := by
  change ∏ j : (Σ i : e.Index, (e.select x y i).Index),
    f ((e.select x y j.1).value j.2) (r*(e.prob j.1*(e.select x y j.1).weight j.2)) = _
  simp only [Fintype.prod_sigma,prodAt,mul_assoc]

theorem sum_mergeAt (e : Step) (x y : Family X) :
    (merge e x y).sumAt r c =
      ∑ i : e.Index, (e.select x y i).sumAt (r*e.prob i) c := by
  change ∑ j : (Σ i : e.Index, (e.select x y i).Index),
    c ((e.select x y j.1).value j.2) (r*(e.prob j.1*(e.select x y j.1).weight j.2)) = _
  simp only [Fintype.sum_sigma,sumAt,mul_assoc]

variable {r P}

theorem every_prependAt {a : X} {x : Family X} (h : (prepend a x).everyAt r P) :
    P a r ∧ x.everyAt r P := by
  have h₀ : P a (r*1) := h none
  exact ⟨by simpa using h₀,fun i => h (some i)⟩

theorem every_mergeAt {e : Step} {x y : Family X} (h : (merge e x y).everyAt r P)
    (i : e.Index) : (e.select x y i).everyAt (r*e.prob i) P := by
  intro j
  rw [mul_assoc]
  exact h ⟨i,j⟩

end SparseCounting.Wide.Window.Family
