import SparseCounting.Exact
import Mathlib.FieldTheory.Finite.Basic

/-!
# Reading residues from sparse digits

A Fermat equality test costs degree p - 1 per unit of place value.
The resulting degree for a modulus q is exactly bounded by q - 1.
-/

open Finset

namespace SparseCounting

variable {n : ℕ} {K : Type*} [Field K]

theorem Sparse.pow {f : Bits n → K} {d s : ℕ} (hf : Sparse f d s) (r : ℕ) :
    Sparse (fun z ↦ f z ^ r) (d * r) (s ^ r) := by
  induction r with
  | zero => simpa using (Sparse.const (n := n) (1 : K))
  | succ r ih =>
    simp only [Nat.mul_succ, pow_succ]
    exact ih.mul hf

theorem add_one_term (b : ℕ) : 2 ^ b + 1 ≤ 2 ^ (b + 1) := by
  rw [pow_succ, Nat.mul_two]
  exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _

variable {p : ℕ} [hp : Fact p.Prime]

/-- Exact equality to an arbitrary field constant. -/
theorem Sparse.test {f : Bits n → ZMod p} {b d : ℕ} (hd : 1 ≤ d)
    (hf : Sparse f d (2 ^ (b * d))) (c : ZMod p) :
    Sparse (fun z ↦ if f z = c then (1 : ZMod p) else 0)
      (d * (p - 1)) (2 ^ ((b + 2) * (d * (p - 1)))) := by
  have ha := hf.add ((Sparse.const (-c)).mono (Nat.zero_le d) le_rfl)
  have hb := (ha.mono le_rfl (add_one_term _)).pow (p - 1)
  have hn := hb.mul (Sparse.const (-1 : ZMod p))
  rw [Nat.add_zero, Nat.mul_one, ← pow_mul] at hn
  have ht := hn.add ((Sparse.const (1 : ZMod p)).mono (Nat.zero_le _) le_rfl)
  refine (ht.mono le_rfl ((add_one_term _).trans (Nat.pow_le_pow_right (by decide) ?_))).congr ?_
  · have h₁ := Nat.mul_le_mul_right (p - 1) hd
    have h₂ : 1 ≤ d * (p - 1) := Nat.mul_pos hd (Nat.sub_pos_of_lt hp.out.one_lt)
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.two_mul]
    omega
  · intro z
    by_cases he : f z = c
    · simp [he, zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt)]
    · have hnz : f z + -c ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr he
      simp [he, ZMod.pow_card_sub_one_eq_one hnz]

theorem next_residue (r v t : ℕ) :
    v % p ^ (r + 1) = t % p ^ (r + 1) ↔
      v % p ^ r = t % p ^ r ∧ (digit p r v : ZMod p) = (digit p r t : ZMod p) := by
  have step (x : ℕ) : x % p ^ (r + 1) = x % p ^ r + p ^ r * digit p r x := by
    rw [← digit_sum, sum_range_succ, digit_sum]
  constructor
  · intro he
    have h := congrArg (fun x ↦ x % p ^ r) he
    simp only [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.le_succ r))] at h
    rw [step, step, h] at he
    exact ⟨h, congrArg (Nat.cast : ℕ → ZMod p)
      (Nat.mul_left_cancel (Nat.pow_pos hp.out.pos) (Nat.add_left_cancel he))⟩
  · rintro ⟨h, he⟩
    have hd := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (show digit p r v < p from Nat.mod_lt _ hp.out.pos),
      ZMod.val_natCast_of_lt (show digit p r t < p from Nat.mod_lt _ hp.out.pos)] at hd
    rw [step, step, hd, h]

/-- Cost of testing a prescribed residue, allowing the trivial modulus 1. -/
theorem residue_indicator {v : Bits n → ℕ} {b : ℕ}
    (hv : HasDigits p (fun w ↦ b * w) v) (r t : ℕ) :
    Sparse (fun z ↦ if v z % p ^ r = t % p ^ r then (1 : ZMod p) else 0)
      (p ^ r - 1) (2 ^ ((b + 2) * (p ^ r - 1))) := by
  induction r with
  | zero => simpa [Nat.mod_one] using (Sparse.const (n := n) (1 : ZMod p))
  | succ r ih =>
    have h := ih.mul ((hv r).test (Nat.pow_pos hp.out.pos) (digit p r t))
    have cost : p ^ r - 1 + p ^ r * (p - 1) = p ^ (r + 1) - 1 := by
      have hl : 0 < p ^ r := Nat.pow_pos hp.out.pos
      have hu : p ^ r ≤ p ^ r * p := Nat.le_mul_of_pos_right _ hp.out.pos
      rw [Nat.mul_sub, Nat.mul_one, pow_succ]
      omega
    rw [← pow_add, ← Nat.mul_add, cost] at h
    refine h.congr ?_
    intro z
    simp only [next_residue, ite_mul, one_mul, zero_mul, ite_and]

theorem Layout.exact_residue {T k : ℕ} (hT : 2 ≤ T) (u : Fin (2 ^ k) → Option (Fin n))
    (j : (Layout.dyadic p T k).plan.Slot) (r t : ℕ) :
    Sparse (fun z ↦ if (Layout.dyadic p T k).value u j z % p ^ r = t % p ^ r
      then (1 : ZMod p) else 0)
      (p ^ r - 1) (2 ^ ((Nat.log 2 T + 4100) * (p ^ r - 1))) :=
  residue_indicator (b := Nat.log 2 T + 4098) (fun a ↦ Layout.exact_digit hT u j a) r t

end SparseCounting
