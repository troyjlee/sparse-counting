import SparseCounting.ResidueMachine
import SparseCounting.TreeMGF

/-!
# Scanning blocks modulo a prime power

Both maps at a split descend to the same residue alphabet. We can reuse
one child register for all its contributions, even if the promotion factor
exceeds the requested modulus.
-/

noncomputable section
open Finset
namespace SparseCounting.Expansion

variable {n q s : ℕ} {K : Type} [Field K]

theorem split_compatible (p m r : ℕ) (b : Bool) :
    Compatible (p^r) (contribution (p^m) b) := by
  intro x
  by_cases h : r ≤ m
  · have hz (y : ℕ) : contribution (p^m) b y % p^r = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      unfold contribution
      split <;> exact dvd_mul_of_dvd_left (pow_dvd_pow p h) _
    rw [hz, hz]
  have hd := pow_dvd_pow p (show m ≤ r by omega)
  cases b with
  | true => simp [contribution, Nat.mod_mod_of_dvd x hd]
  | false =>
    obtain ⟨k,hk⟩ := hd
    have eq (y : ℕ) : (p^m * y) % (p^m * k) = p^m * (y % k) :=
      (Nat.mul_mod_mul_left _ _ _)
    simp only [contribution, Bool.false_eq_true, ↓reduceIte, hk, eq,
      Nat.mod_mul_right_div_self, Nat.mod_mod]

namespace Tree

theorem fits_of_register {v : Bits n → ℕ} (P : Register n q K) (h : Represents P v)
    (hs : ∀ i, (P i).support.card ≤ s) : Fits K q s v := by
  intro i
  refine ⟨↥(P i).support, inferInstance, fun a ↦ P i a, Subtype.val, ?_, ?_, ?_⟩
  · simpa using hs i
  · exact fun a ↦ by simpa using (card_le_univ a.val)
  · intro z
    dsimp only
    rw [← h z i, eval_sum]
    exact (Finset.sum_coe_sort _ _).symm

theorem safe_input (hs : 2 ≤ s) (i : Option (Fin n)) :
    (input i).Safe K q s := by
  refine fits_of_register _ (load_spec i) (fun t ↦ le_trans ?_ hs)
  have h (a : Finset (Fin n)) (c : K) : (Finsupp.single a c).support.card ≤ 1 :=
    (card_le_card Finsupp.support_single_subset).trans_eq (card_singleton _)
  cases i with
  | none => simp only [load, add_zero]; exact (h _ _).trans (by decide)
  | some j =>
    exact (card_le_card Finsupp.support_add).trans ((card_union_le _ _).trans
      (Nat.add_le_add (h _ _) (h _ _)))

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def scan (f : ℕ → ℕ) (a : ι → Tree n) : Tree n :=
  (univ : Finset ι).toList.foldr (fun i t ↦ join f t (a i)) (input none)

/-- Every partial register must fit, including the initial all-zero sum. -/
theorem scan_spec {f : ℕ → ℕ} (a : ι → Tree n) {B : ℕ} (hs : 2 ≤ s)
    (hf : Compatible q f) (ha : ∀ i, (a i).Safe K q s) (hb : ∀ i, (a i).nodes ≤ B)
    (h : ∀ S : Finset ι, Fits K q s (fun z ↦ ∑ i ∈ S, f ((a i).val z))) :
    (scan f a).Safe K q s ∧ (scan f a).nodes ≤ 1 + Fintype.card ι * (B+1) ∧
    ∀ z, (scan f a).val z = ∑ i, f ((a i).val z) := by
  let go (l : List ι) := l.foldr (fun i t ↦ join f t (a i)) (input none)
  suffices ∀ l : List ι, l.Nodup → (go l).Safe K q s ∧
      (go l).nodes ≤ 1 + l.length * (B+1) ∧
      ∀ z, (go l).val z = ∑ i ∈ l.toFinset, f ((a i).val z) by
    simpa only [go, scan, toList_toFinset, length_toList, card_univ] using
      this _ (nodup_toList (univ : Finset ι))
  intro l hl
  induction l with
  | nil =>
    refine ⟨safe_input hs _, by simp [go, nodes], ?_⟩
    simp [go, val, wire]
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    obtain ⟨h1,h2,h3⟩ := ih hn
    have e (z) : (go (i::l)).val z = ∑ j ∈ (i::l).toFinset, f ((a j).val z) := by
      change (go l).val z + f ((a i).val z) = _
      rw [h3, List.toFinset_cons, sum_insert (by simpa using hi), add_comm]
    refine ⟨⟨hf,h1,ha i, ?_⟩, ?_, e⟩
    · rw [show (join f (go l) (a i)).val = _ from funext e]
      exact h _
    · change (go l).nodes + (a i).nodes + 1 ≤ 1 + (l.length+1) * (B+1)
      rw [Nat.succ_mul]
      have := hb i
      omega

end Tree
end SparseCounting.Expansion
