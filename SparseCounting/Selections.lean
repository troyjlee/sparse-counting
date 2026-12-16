import SparseCounting.Digits
import Mathlib.Data.Fintype.Option

/-!
# Counting selections and identifying a residue in a short interval
-/

open Finset

namespace SparseCounting
variable {ι : Type*} [Fintype ι]

/-- At most k selections with repetitions can be described by k labels,
each of which can be left blank. We construct a finite cover by induction. -/
theorem bounded_profiles (k : ℕ) :
    ∃ S : Finset (ι → ℕ), S.card ≤ (Fintype.card ι + 1)^k ∧
      ∀ f : ι → ℕ, (∑ i, f i) ≤ k → f ∈ S := by
  classical
  induction k with
  | zero =>
    refine ⟨{0}, by simp, fun f hf ↦ ?_⟩
    apply Finset.mem_singleton.mpr
    funext i
    exact Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hf)
  | succ k ih =>
    obtain ⟨S, hcard, hmem⟩ := ih
    let addOne : ((ι → ℕ) × Option ι) → (ι → ℕ) :=
      fun a i ↦ a.1 i + if some i = a.2 then 1 else 0
    refine ⟨(S ×ˢ (univ : Finset (Option ι))).image addOne, ?_, ?_⟩
    · apply Finset.card_image_le.trans
      rw [Finset.card_product, Finset.card_univ, Fintype.card_option, pow_succ]
      exact Nat.mul_le_mul_right _ hcard
    intro f hf
    by_cases h : ∃ j, 0 < f j
    · obtain ⟨j, hj⟩ := h
      let g : ι → ℕ := fun i ↦ f i - if i = j then 1 else 0
      have eq (i) : g i + (if i = j then 1 else 0) = f i := by
        by_cases e : i = j
        · subst i
          simp [g, Nat.sub_add_cancel hj]
        · simp [g, e]
      have hsum : (∑ i, g i) + 1 = ∑ i, f i := by
        calc
          _ = ∑ i, (g i + if i = j then 1 else 0) := by simp [sum_add_distrib]
          _ = _ := Finset.sum_congr rfl fun i _ ↦ eq i
      have hg : (∑ i, g i) ≤ k := by omega
      refine Finset.mem_image.mpr ⟨(g, some j), mem_product.mpr
        ⟨hmem g hg, mem_univ _⟩, ?_⟩
      funext i
      simpa only [addOne, Option.some.injEq] using eq i
    · have hz : ∀ j, f j = 0 := fun j ↦ Nat.eq_zero_of_not_pos fun hj ↦ h ⟨j, hj⟩
      refine Finset.mem_image.mpr ⟨(f, none), mem_product.mpr
        ⟨hmem f (by simp [hz]), mem_univ _⟩, ?_⟩
      funext i
      simp [addOne]

/-- Bound the number of terms in a weighted coefficient expansion. -/
theorem selection_count (e : ι → ℕ) (M w : ℕ) (hM : 0 < M)
    (he : ∀ i, M ≤ e i) (S : Finset (ι → ℕ))
    (hS : ∀ f ∈ S, ∑ i, e i * f i = w) :
    S.card ≤ (Fintype.card ι + 1)^(w / M) := by
  obtain ⟨T, ht, hm⟩ := bounded_profiles (ι := ι) (w / M)
  apply le_trans _ ht
  exact Finset.card_le_card fun f hf ↦
    hm f (selection_bounds e e f M w hM (fun _ ↦ le_rfl) he (hS f hf)).2

/-- A table entry is uniquely determined by a residue and a half-open interval
of length q containing that entry. -/
theorem interval_unique {q a x y : ℕ} (hx : a ≤ x) (hx' : x < a + q)
    (hy : a ≤ y) (hy' : y < a + q) (h : x % q = y % q) : x = y := by
  have hc : a + (x - a) ≡ a + (y - a) [MOD q] := by
    rw [Nat.add_sub_of_le hx, Nat.add_sub_of_le hy]
    exact h
  have he := (Nat.ModEq.add_left_cancel' a hc).eq_of_lt_of_lt (by omega) (by omega)
  omega

end SparseCounting
