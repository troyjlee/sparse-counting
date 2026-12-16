import SparseCounting.WideWindowEntry
import SparseCounting.WideCycloSeparate

/-!
# Separation of all three labels at one node

There are q²(B+T−1)^κ copies. The first parameter extracts the
constant term of the window product and the second separates the
labels. The surviving scale is q^(κ+2). The third leg may carry a
different label from the second until the window sum removes it.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window.Step
open Cyclo

abbrev Copies (q κ B T : ℕ) := Source q κ B T × Fin q

theorem copies_card (q κ B T : ℕ) :
    Fintype.card (Copies q κ B T) = q^2 * (B+T-1)^κ := by
  rw [Fintype.card_prod,source_card,Fintype.card_fin]
  ring

variable (e : Step) (R : Type*) [CommRing R]
variable {ι : Type*} {m q κ B T : ℕ}

/-- Coefficient contraction in one source copy. Each leg uses its own
label. The unshared labels select the word at every window position. -/
def atom (hq : 0 < q) (label : ι ↪ (Fin κ → Fin B)) (word : ι ↪ (Fin m → e.Index))
    (i l r : ι) (j k : Fin κ → Fin T) (x : Fin m → Fin e.a)
    (y : e.Ys (word l)) (z : e.Zs (word r)) (s : Copies q κ B T) : Ext R q :=
  (Cyclo.shared R s.1.1 s.1.2 (label i) *
    second R s.1.1 s.1.2 (label l) j *
    third R s.1.1 s.1.2 (label r) k) *
    e.evaluated R hq s.2.val (word l) (word r) x y z

theorem isolate [DecidableEq ι] (label : ι ↪ (Fin κ → Fin B))
    (word : ι ↪ (Fin m → e.Index)) (hm : m < q)
    (hq : B+T-1 ≤ q) (hdeg : κ*(B-1)^2 < q)
    (i l r : ι) (j k : Fin κ → Fin T) (x : Fin m → Fin e.a)
    (y : e.Ys (word l)) (z : e.Zs (word r)) :
    (∑ s : Copies q κ B T, e.atom R (Nat.zero_lt_of_lt hm)
      label word i l r j k x y z s) =
    if i=l ∧ l=r ∧ j=k then (q : Ext R q)^(κ+2) *
      e.product (Ext R q) (word l) (word r) x y z else 0 := by
  unfold atom
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum,word_sum e R hm]
  rw [← sum_mul]
  by_cases hl : l=r
  · subst r
    rw [ite_eq_left rfl,separate_labels R label hq hdeg]
    by_cases h : i=l ∧ j=k
    · rw [ite_eq_left h,ite_eq_left ⟨h.1,rfl,h.2⟩]
      rw [show κ+2 = (κ+1)+1 from rfl,pow_succ]
      ring
    · simp [h]
  · rw [ite_eq_right (word.injective.ne hl),mul_zero,ite_eq_right (fun h => hl h.2.1)]

end SparseCounting.Wide.Window.Step
