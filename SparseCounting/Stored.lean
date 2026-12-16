import SparseCounting.Expansion
import SparseCounting.Budget

/-!
# Digit bounds at the leaves and both outputs of a split
-/

open Finset Polynomial

namespace SparseCounting

variable {n p : ℕ} [hp : Fact p.Prime] {ι : Type*} [Fintype ι]

/-- A separate exact expansion for every base-p digit of an integer-valued function. -/
def HasDigits (p : ℕ) [Fact p.Prime] (B : ℕ → ℕ) (v : Bits n → ℕ) : Prop :=
  ∀ a : ℕ, Sparse (fun z ↦ (digit p a (v z) : ZMod p)) (p ^ a) (2 ^ B (p ^ a))

/-- An input wire is either an actual bit or a padded zero. -/
def wire : Option (Fin n) → Bits n → ℕ
  | none, _ => 0
  | some i, z => if z i then 1 else 0

omit hp in
theorem wire_le (i : Option (Fin n)) (z : Bits n) : wire i z ≤ 1 := by
  cases i <;> simp [wire]
  split <;> decide

theorem sparse_wire (i : Option (Fin n)) :
    Sparse (fun z ↦ (wire i z : ZMod p)) 1 1 := by
  cases i with
  | none => simpa [wire] using
      (Sparse.const (n := n) (0 : ZMod p)).mono (by decide : 0 ≤ 1) le_rfl
  | some i => simpa [wire, bit, apply_ite Nat.cast] using
      (Sparse.coord (K := ZMod p) i)

/-- At a leaf apply coefficient extraction directly to the 0/1 exponents. -/
theorem leaf_digits {T k : ℕ} (hk : 2 ^ k ≤ T) (u : Fin (2 ^ k) → Option (Fin n)) :
    HasDigits p (budget T k) (fun z ↦ ∑ i, wire (u i) z) := by
  intro a
  have hc : Fintype.card (Fin (2 ^ k)) + 1 ≤ 2 ^ (k + 1) := by
    rw [Fintype.card_fin, pow_succ, Nat.mul_two]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _
  have h := sparse_coeff (p := p) (fun _ ↦ 0) (by simp)
    (fun i ↦ wire (u i)) (fun _ ↦ 1) (fun _ ↦ 1)
    (fun i z ↦ (wire_le _ _).trans_lt hp.out.one_lt)
    (fun i ↦ by simpa using sparse_wire (p := p) (u i))
    1 (p ^ a) (k + 1) (by decide) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hc
  refine (h.mono le_rfl (Nat.pow_le_pow_right (by decide) ?_)).congr ?_
  · rw [Nat.zero_add, Nat.div_one]
    exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.le_log_of_pow_le (by decide) hk) 2)).trans (Nat.le_add_right _ _)
  · intro z
    simp only [pow_one, Finset.prod_pow_eq_pow_sum, coeff_digit]

/-- Both branches use the same expansion. The original place is p^(a+j)
and the new one is p^(m+j). Take a = 0 for low and a = m for high. -/
theorem sparse_promoted (v : ι → Bits n → ℕ) {T h k m r a : ℕ}
    (hv : ∀ i, HasDigits p (budget T h) (v i)) (hh : h < k)
    (ha : a ≤ m) (hm : 2 ^ (k / 16) ≤ p ^ m)
    (hK : Fintype.card ι ≤ 2 ^ k) (hr : r ≤ 3 * k + 1) (w : ℕ) :
    Sparse (fun z ↦ (∏ i, promoted p m r (v i z / p ^ a)).coeff w)
      w (2 ^ budget T k w) := by
  let D : ι × Fin r → ℕ := fun ij ↦ p ^ (a + ij.2.val)
  let E : ι × Fin r → ℕ := fun ij ↦ p ^ (m + ij.2.val)
  let V : ι × Fin r → Bits n → ℕ := fun ij z ↦ digit p ij.2.val (v ij.1 z / p ^ a)
  have hs (ij : ι × Fin r) :
      Sparse (fun z ↦ (V ij z : ZMod p)) (D ij) (2 ^ budget T h (D ij)) := by
    simpa only [D, V, digit, Nat.div_div_eq_div_mul, pow_add] using
      hv ij.1 (a + ij.2.val)
  have hc : Fintype.card (ι × Fin r) + 1 ≤ 2 ^ (2 * k + 3) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact factor_count hK hr
  have ht := sparse_coeff (budget T h) (budget_superadd T h) V D E
    (fun _ _ ↦ Nat.mod_lt _ hp.out.pos) hs (p ^ m) w (2 * k + 3)
    (Nat.pow_pos hp.out.pos)
    (fun _ ↦ Nat.pow_le_pow_right hp.out.pos (Nat.add_le_add_right ha _))
    (fun _ ↦ Nat.pow_le_pow_right hp.out.pos (Nat.le_add_right _ _)) hc
  refine (ht.mono le_rfl (Nat.pow_le_pow_right (by decide) (budget_step hh hm _ _))).congr ?_
  intro z
  rw [Fintype.prod_prod_type]
  apply congrArg (fun f : (ZMod p)[X] ↦ f.coeff w)
  apply Finset.prod_congr rfl
  intro i _
  exact Fin.prod_univ_eq_prod_range
    (fun j ↦ (1 + (X : (ZMod p)[X]) ^ (p ^ (m + j))) ^ digit p j (v i z / p ^ a)) r

/-- The promoted remainder needs precisely the low m digits of each child. -/
theorem low_digits (v : ι → Bits n → ℕ) {T h k : ℕ}
    (hv : ∀ i, HasDigits p (budget T h) (v i)) (hh : h < k)
    (hK : Fintype.card ι ≤ 2 ^ k) :
    HasDigits p (budget T k) (fun z ↦ low (p ^ promotion p k) (fun i ↦ v i z)) := by
  intro b
  obtain ⟨hl, hu⟩ := promotion_bounds hp.out.two_le k
  have h := sparse_promoted v (r := promotion p k) hv hh (Nat.zero_le _) hu hK
    (by omega) (p ^ b)
  refine h.congr ?_
  intro z
  simp only [pow_zero, Nat.div_one]
  exact low_coeff b _ (fun i ↦ v i z)

/-- A bound on the child values supplies a finite digit range for the high part. -/
theorem high_digits (v : ι → Bits n → ℕ) {T h k : ℕ}
    (hv : ∀ i, HasDigits p (budget T h) (v i)) (hh : h < k)
    (hK : Fintype.card ι ≤ 2 ^ k) (hval : ∀ i z, v i z < p ^ (3 * h + 1)) :
    HasDigits p (budget T k) (fun z ↦ high (p ^ promotion p k) (fun i ↦ v i z)) := by
  intro b
  have hm := (promotion_bounds hp.out.two_le k).2
  have h := sparse_promoted v (r := 3 * h + 1) hv hh le_rfl hm hK (by omega) (p ^ b)
  exact h.congr (fun z ↦ high_coeff b _ (3 * _ + 1) (fun i ↦ v i z)
    (fun i ↦ (Nat.div_le_self _ _).trans_lt (hval i z)))

end SparseCounting
