import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting words of a prescribed type

Label each of the mᵢ occurrences of symbol i separately. Ordering these
distinct slots gives every word of the designated type exactly ∏ᵢ mᵢ!
times. This also identifies the concrete positions of each child.
-/

open Finset
open scoped Nat
noncomputable section
namespace SparseCounting.Wide.TypeCount

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {M : ℕ} {m : ι → ℕ}

/-- Number of occurrences of a symbol in a word. -/
def count (w : Fin M → ι) (i : ι) : ℕ := Fintype.card {t // w t = i}

abbrev Word (M : ℕ) (m : ι → ℕ) := {w : Fin M → ι // ∀ i, count w i = m i}

theorem sum_count (w : Fin M → ι) : ∑ i, count w i = M := by
  simpa only [count, Fintype.card_sigma, Fintype.card_fin] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv w)

omit [Fintype ι] in
theorem count_le (w : Fin M → ι) (i : ι) : count w i ≤ M := by
  simpa only [count, Fintype.card_fin] using Fintype.card_subtype_le (fun t ↦ w t = i)

theorem word_card_le (M : ℕ) (m : ι → ℕ) :
    Fintype.card (Word M m) ≤ Fintype.card ι ^ M := by
  simpa only [Word, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_subtype_le (fun w : Fin M → ι ↦ ∀ i, count w i = m i)

/-- An ordering of the positions of symbol i in a word. -/
def positions (w : Word M m) (i : ι) : Fin (m i) ≃ {t // w.val t = i} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact (w.property i).symm)

/-- All digit positions grouped by symbol. -/
def grouping (w : Word M m) : (Σ i, Fin (m i)) ≃ Fin M :=
  (Equiv.sigmaCongrRight (positions w)).trans (Equiv.sigmaFiberEquiv w.val)

omit [Fintype ι] in
theorem grouping_symbol (w : Word M m) (i : ι) (t : Fin (m i)) :
    w.val (grouping w ⟨i, t⟩) = i := (positions w i t).property

private abbrev Labelled (M : ℕ) (m : ι → ℕ) :=
  Σ w : Word M m, (i : ι) → Fin (m i) ≃ {t // w.val t = i}

private def arrange (L : Labelled M m) : (Σ i, Fin (m i)) ≃ Fin M :=
  (Equiv.sigmaCongrRight L.2).trans (Equiv.sigmaFiberEquiv L.1.val)

omit [Fintype ι] in
private theorem arrange_symbol (L : Labelled M m) (a : Σ i, Fin (m i)) :
    L.1.val (arrange L a) = a.1 := (L.2 a.1 a.2).property

omit [Fintype ι] in
private theorem arrange_injective : Function.Injective (arrange (M := M) (m := m)) := by
  intro L K hk
  have hword : L.1 = K.1 := by
    refine Subtype.ext (funext fun t ↦ ?_)
    obtain ⟨a, rfl⟩ := (arrange L).surjective t
    rw [arrange_symbol L, hk, arrange_symbol K]
  obtain ⟨w, f⟩ := L
  obtain ⟨w', g⟩ := K
  change w = w' at hword
  subst w'
  have he : f = g := by
    refine funext fun i ↦ Equiv.ext fun a ↦ Subtype.ext ?_
    exact DFunLike.congr_fun hk ⟨i, a⟩
  rw [he]

private def slot (e : (Σ i, Fin (m i)) ≃ Fin M) (i : ι) :
    Fin (m i) ≃ {t // (e.symm t).1 = i} := by
  refine Equiv.ofBijective (fun a ↦ ⟨e ⟨i, a⟩, by simp⟩) ⟨?_, ?_⟩
  · intro a b h
    exact eq_of_heq (Sigma.mk.inj (e.injective (congrArg Subtype.val h))).2
  · rintro ⟨t, ht⟩
    obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective t
    simp only [Equiv.symm_apply_apply] at ht
    subst j
    exact ⟨a, rfl⟩

omit [Fintype ι] in
private theorem arrange_surjective : Function.Surjective (arrange (M := M) (m := m)) := by
  intro e
  let w : Word M m := ⟨fun t ↦ (e.symm t).1, fun i ↦
    (Fintype.card_congr (slot e i).symm).trans (Fintype.card_fin _)⟩
  exact ⟨⟨w, slot e⟩, Equiv.ext fun _ ↦ rfl⟩

theorem word_factorial (hm : ∑ i, m i = M) :
    (∏ i, (m i)!) * Fintype.card (Word M m) = M ! := by
  let e : (Σ i, Fin (m i)) ≃ Fin M :=
    Fintype.equivOfCardEq (by simp [hm])
  have he := (Fintype.card_congr
    (Equiv.ofBijective arrange ⟨arrange_injective, arrange_surjective⟩)).trans
      (Fintype.card_equiv e)
  have hslot (w : Word M m) (i : ι) :
      Fintype.card (Fin (m i) ≃ {t // w.val t = i}) = (m i)! := by
    rw [Fintype.card_equiv (positions w i), Fintype.card_fin]
  simpa only [Labelled, Fintype.card_sigma, Fintype.card_pi, hslot, Fintype.card_fin, hm,
    sum_const, card_univ, smul_eq_mul, mul_comm] using he

theorem word_card (hm : ∑ i, m i = M) :
    Fintype.card (Word M m) = Nat.multinomial univ m := by
  apply Nat.eq_of_mul_eq_mul_left (prod_pos (fun i (_ : i ∈ univ) ↦ Nat.factorial_pos (m i)))
  rw [word_factorial hm, Nat.multinomial_spec, hm]

end SparseCounting.Wide.TypeCount
