import SparseCounting.Average
import SparseCounting.Majority
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Real.Sqrt

/-!
# Bounding the central band for moderate accuracy
-/

noncomputable section
open Finset
namespace SparseCounting

theorem central_square (k : ℕ) :
    (k + (1 : ℝ)) * (k.centralBinom : ℝ)^2 ≤ ((2 : ℝ)^(2*k))^2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have he : ((k : ℝ)+1) * (Nat.centralBinom (k+1) : ℝ) =
        2 * (2*k+1) * (Nat.centralBinom k : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    rw [Nat.cast_succ, Nat.mul_succ, pow_add]
    apply le_of_mul_le_mul_left _ (show 0 < ((k : ℝ)+1)^2 by positivity)
    calc
      _ = ((k : ℝ)+1+1) * (((k : ℝ)+1) * (Nat.centralBinom (k+1) : ℝ))^2 := by ring
      _ = ((k : ℝ)+1+1) * (2 * (2*k+1))^2 * (k.centralBinom : ℝ)^2 := by
        rw [he, mul_pow (2 * _), mul_assoc]
      _ ≤ (16 * ((k : ℝ)+1)^2 * (k+1)) * (k.centralBinom : ℝ)^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      _ = (16 * ((k : ℝ)+1)^2) * ((k+1) * (k.centralBinom : ℝ)^2) := by ring
      _ ≤ (16 * ((k : ℝ)+1)^2) * ((2 : ℝ)^(2*k))^2 := by gcongr
      _ = _ := by ring

theorem atom_square (n i : ℕ) :
    (n : ℝ) * (n.choose i : ℝ)^2 ≤ 2 * ((2 : ℝ)^n)^2 := by
  let k := n/2
  have hn : (n : ℝ) ≤ 2 * ((k : ℝ)+1) := by
    exact_mod_cast (show n ≤ 2 * (k+1) by unfold k; omega)
  have hu : (n : ℝ) * (k.centralBinom : ℝ)^2 ≤ 2 * ((2 : ℝ)^(2*k))^2 :=
    (mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (central_square k) (by norm_num))
  have he (j) : (2*k).choose j ≤ k.centralBinom := by
    simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.choose_le_middle j (2*k)
  rcases (show n = 2*k ∨ n = 2*k+1 by unfold k; omega) with e | e
  · have h : (n.choose i : ℝ) ≤ k.centralBinom := by
      exact_mod_cast (show n.choose i ≤ k.centralBinom by rw [e]; exact he _)
    rw [← e] at hu
    exact le_trans (by gcongr) hu
  · have h : (n.choose i : ℝ) ≤ 2 * (k.centralBinom : ℝ) := by
      suffices n.choose i ≤ 2 * k.centralBinom by exact_mod_cast this
      rw [e, two_mul k.centralBinom]
      cases i with
      | zero => simpa using (he 0).trans (Nat.le_add_right _ k.centralBinom)
      | succ i => rw [Nat.choose_succ_succ]; exact Nat.add_le_add (he _) (he _)
    calc
      _ ≤ (n : ℝ) * (2 * (k.centralBinom : ℝ))^2 := by gcongr
      _ = 4 * (n * (k.centralBinom : ℝ)^2) := by ring
      _ ≤ 4 * (2 * ((2 : ℝ)^(2*k))^2) := by gcongr
      _ = _ := by rw [e, pow_succ]; ring

theorem layer_chance (n i : ℕ) :
    chance (fun z : Bits n ↦ (ones z).card = i) = (n.choose i : ℝ) / 2^n := by
  have he : failures (fun z : Bits n ↦ (ones z).card = i) = n.choose i := by
    rw [failures_card]
    have h : Fintype.card {u : Finset (Fin n) // u.card = i} = n.choose i := by
      rw [Fintype.card_subtype, show (univ.filter fun u : Finset (Fin n) ↦ u.card = i) =
          powersetCard i univ by ext; simp, card_powersetCard, card_univ, Fintype.card_fin]
    rw [← h]
    exact Fintype.card_congr ⟨fun z ↦ ⟨ones z.val,z.property⟩, fun u ↦ ⟨vertex u.val, by
      rw [ones_vertex]; exact u.property⟩, fun z ↦ Subtype.ext (vertex_ones _),
      fun u ↦ Subtype.ext (ones_vertex _)⟩
  rw [chance_fraction, he]
  simp [Bits]

theorem layer_le {n : ℕ} (hn : 0 < n) (i : ℕ) :
    chance (fun z : Bits n ↦ (ones z).card = i) ≤ 2 / Real.sqrt n := by
  rw [layer_chance, div_le_div_iff₀ (by positivity) (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
  nlinarith [atom_square n i, sq_nonneg ((2 : ℝ)^n)]

theorem small_tail {n h : ℕ} (hn : 0 < n) (hh : 32 * (h : ℝ) ≤ Real.sqrt n) :
    2/5 ≤ chance (fun z : Bits n ↦ (ones z).card ≤ threshold n - h) := by
  let E (z : Bits n) := (ones z).card ≤ threshold n - h
  let F (i : Fin (2*h)) (z : Bits n) := (ones z).card = threshold n - h + 1 + i.val
  let e : Equiv.Perm (Bits n) := ⟨flipBits, flipBits, flipBits_twice, flipBits_twice⟩
  have hu (z : Bits n) : (E z ∨ E (e z)) ∨ ∃ i, F i z := by
    by_cases ht : E z ∨ E (e z)
    · exact Or.inl ht
    push Not at ht
    change ¬ E z ∧ ¬ E (flipBits z) at ht
    unfold E at ht
    rw [ones_flipBits] at ht
    right
    unfold F threshold
    unfold threshold at ht
    exact ⟨⟨(ones z).card - ((n+1)/2 - h + 1), by omega⟩, by simp; omega⟩
  have hb := (chance_union (fun z ↦ E z ∨ E (e z)) (fun z ↦ ∃ i, F i z)).trans
    (add_le_add (chance_union E (fun z ↦ E (e z))) (chance_exists_le F (fun _ ↦ layer_le hn _)))
  rw [chance_true _ hu, chance_equiv e E, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hb
  have ht : 2 * (h : ℝ) * (2 / Real.sqrt n) ≤ 1/8 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  change 2/5 ≤ chance E
  linarith

end SparseCounting
