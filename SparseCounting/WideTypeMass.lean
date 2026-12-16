import SparseCounting.WideTypeCount
import Mathlib.Tactic.Ring

/-!
# Exact polynomial estimates for integer type masses

With integer symbol weights mᵢ, the most massive type of a length-M
word is m whenever ∑ᵢmᵢ = M. We compare factorial ratios one coordinate
at a time. There are at most (M+1)^r types, so this maximum accounts for
at least that fraction of the total mass. No asymptotic estimates enter.
-/

open Finset
open scoped Nat
noncomputable section
namespace SparseCounting.Wide.TypeCount

/-- The Poisson weight at its integral mean is maximal.
This cross-multiplied form also covers m = 0. -/
theorem factorial_ratio (m n : ℕ) : m ! * m^n ≤ n ! * m^m := by
  rcases le_total m n with h | h
  · have h' := Nat.mul_le_mul_right (m^m) (Nat.factorial_mul_pow_sub_le_factorial h)
    rwa [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel h] at h'
  · have he := Nat.factorial_mul_descFactorial (Nat.sub_le m n)
    rw [Nat.sub_sub_self h] at he
    have h' : m ! ≤ n ! * m^(m-n) := he ▸
      Nat.mul_le_mul_left (n !) (Nat.descFactorial_le_pow m (m-n))
    have h'' := Nat.mul_le_mul_right (m^n) h'
    rwa [Nat.mul_assoc (n !), ← pow_add, Nat.sub_add_cancel h] at h''

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {M : ℕ} {m : ι → ℕ}

/-- Unnormalised mass of all words with multiplicities n and symbol weights m. -/
def mass (M : ℕ) (m n : ι → ℕ) :=
  Fintype.card (Word M n) * ∏ i, m i ^ n i

theorem mass_maximal (hm : ∑ i, m i = M) (n : ι → ℕ) : mass M m n ≤ mass M m m := by
  by_cases hn : ∑ i, n i = M
  · have hprod := prod_le_prod (s := univ) (fun i (_ : i ∈ univ) ↦ factorial_ratio (m i) (n i))
    rw [prod_mul_distrib, prod_mul_distrib] at hprod
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos M)
    calc
      _ = (Fintype.card (Word M m) * Fintype.card (Word M n)) *
          ((∏ i, (m i)!) * ∏ i, m i ^ n i) := by
        rw [← word_factorial hm, mass]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hprod
      _ = M ! * mass M m m := by rw [← word_factorial hn, mass]; ring
  · have hz : Fintype.card (Word M n) = 0 := by
      apply Fintype.card_eq_zero_iff.mpr
      refine ⟨fun w ↦ hn ?_⟩
      exact (sum_congr rfl fun i _ ↦ (w.property i).symm).trans (sum_count w.val)
    simp [mass, hz]

/-- Encode every type in the full box of size (M+1)^r. -/
def profile (w : Fin M → ι) (i : ι) : Fin (M+1) := ⟨count w i, Nat.lt_succ_of_le (count_le w i)⟩

omit [Fintype ι] in
theorem profile_iff (w : Fin M → ι) (n : ι → Fin (M+1)) :
    profile w = n ↔ ∀ i, count w i = (n i).val := by
  exact ⟨fun h i ↦ congrArg Fin.val (congrFun h i), fun h ↦ funext fun i ↦ Fin.ext (h i)⟩

theorem product_word (w : Fin M → ι) (m : ι → ℕ) :
    ∏ t, m (w t) = ∏ i, m i ^ count w i := by
  rw [← Fintype.prod_fiberwise w (fun t ↦ m (w t))]
  refine prod_congr rfl fun i _ ↦ ?_
  calc
    _ = ∏ _ : {t // w t = i}, m i := prod_congr rfl fun t _ ↦ congrArg m t.property
    _ = _ := by rw [prod_const, card_univ, count]

theorem mass_profile (m : ι → ℕ) (n : ι → Fin (M+1)) :
    ∑ w : {w : Fin M → ι // profile w = n}, ∏ t, m (w.val t) =
      mass M m (fun i ↦ (n i).val) := by
  have hc : Fintype.card {w : Fin M → ι // profile w = n} =
      Fintype.card (Word M (fun i ↦ (n i).val)) :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun w ↦ profile_iff w n)
  trans ∑ _ : {w : Fin M → ι // profile w = n}, ∏ i, m i ^ (n i).val
  · refine sum_congr rfl fun w _ ↦ ?_
    rw [product_word]
    exact prod_congr rfl fun i _ ↦ congrArg (fun d ↦ m i ^ d) ((profile_iff w.val n).mp w.property i)
  · rw [sum_const, card_univ, hc, smul_eq_mul, mass]

theorem mass_sum (M : ℕ) (m : ι → ℕ) :
    ∑ n : ι → Fin (M+1), mass M m (fun i ↦ (n i).val) = (∑ i, m i)^M := by
  rw [← show (∏ _ : Fin M, ∑ i, m i) = (∑ i, m i)^M by simp,
    Fintype.prod_sum (fun _ : Fin M ↦ m),
    ← Fintype.sum_fiberwise profile (fun w : Fin M → ι ↦ ∏ t, m (w t))]
  exact sum_congr rfl fun n _ ↦ (mass_profile m n).symm

/-- Both estimates as integer inequalities. -/
theorem mass_bounds (hm : ∑ i, m i = M) :
    mass M m m ≤ M^M ∧ M^M ≤ (M+1)^Fintype.card ι * mass M m m := by
  have hs := mass_sum M m
  rw [hm] at hs
  constructor
  · let n : ι → Fin (M+1) := fun i ↦ ⟨m i, Nat.lt_succ_of_le
      ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_eq hm)⟩
    rw [← hs]
    exact single_le_sum (f := fun a : ι → Fin (M+1) ↦ mass M m (fun i ↦ (a i).val))
      (fun _ _ ↦ Nat.zero_le _) (mem_univ n)
  · rw [← hs]
    refine (sum_le_sum (g := fun _ ↦ mass M m m) (fun _ _ ↦ mass_maximal hm _)).trans_eq ?_
    simp

end SparseCounting.Wide.TypeCount
