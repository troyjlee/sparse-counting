import SparseCounting.NearExecution

/-!
# Batched exact Hamming nearest neighbors

The output is a database index for every query. Correctness, the
simultaneous error bound and the dimensions of every matrix product
are unconditional. The work estimate takes the price of short binary
matrix products as an explicit hypothesis.
-/

noncomputable section
namespace SparseCounting.Nearest

variable {N d C k : ℕ} {c : ℝ}

theorem short_calls (hn : 2 ≤ N) (hc : 1 ≤ c) (hd : d = ⌈c * Real.logb 2 N⌉₊)
    (β : ℝ) :
    let S := plan hn hc d β
    ∀ (w : S.Tape) (a : S.Calls), width S.B (w a.1).1 ^ 8 ≤ S.h := by
  intro S w a
  obtain ⟨_,_,_,hr,hf,_⟩ := plan_bounds hn hc hd β
  have hg : S.g ≠ 1 := fun he ↦ (Nat.not_lt_zero a.1.val)
    (a.1.isLt.trans_eq (hr he))
  exact (hf hg (w a.1).1).2

def allowance (N d C k : ℕ) (c β : ℝ) :=
  640 * ((C:ℝ)+1) * ((⌈β⌉₊:ℝ)+3) * (N:ℝ)^((2:ℝ)-saving/c) * ((d:ℝ)+1)^(k+3)

theorem total_work (hn : 2 ≤ N) (hc : 1 ≤ c) (hd : d = ⌈c * Real.logb 2 N⌉₊)
    (β : ℝ) {price : ℕ → ℕ → ℕ} (hp : ShortProducts price C k) :
    let S := plan hn hc d β
    ∀ w : S.Tape, S.bits ≤ S.work price w ∧ (S.work price w : ℝ) ≤ allowance N d C k c β := by
  intro S w
  obtain ⟨hg,hh,hr,hz,hf,hv⟩ := plan_bounds hn hc hd β
  refine ⟨S.bits_le_work hz price w, ?_⟩
  have hw := (work_le S hp hg (hh.trans (dimensions hn hc hd).2.1) hf w).trans
    (Nat.mul_le_mul_right _ hr)
  have hu := Nat.cast_le (α := ℝ) |>.mpr hw
  push_cast at hu
  refine hu.trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv
    (by positivity : (0:ℝ) ≤ 80*(C+1)*(d+1:ℝ)^(k+2)))
    (by positivity : (0:ℝ) ≤ ((⌈β⌉₊:ℝ)+3)*(d+1))).trans_eq ?_
  unfold allowance
  ring

end SparseCounting.Nearest

namespace SparseCounting
open Nearest

/-- One absolute saving works for every c ≥ 1. The theorem allows any
real β, in particular any prescribed positive error exponent. The work
bound is pointwise on fixed-length binary tapes. -/
theorem batched_hamming :
    0 < saving ∧ ∀ (N d : ℕ) [NeZero N] (hn : 2 ≤ N) (c : ℝ) (hc : 1 ≤ c)
      (_hd : d = ⌈c * Real.logb 2 N⌉₊) (β : ℝ),
    let S := plan hn hc d β
    (∀ X Y : Data N d, chance (fun u ↦ Failure X Y (S.run X Y u)) ≤ (N:ℝ)^(-β)) ∧
    (∀ (w : S.Tape) (a : S.Calls), width S.B (w a.1).1 ^ 8 ≤ S.h) ∧
    ∀ (price : ℕ → ℕ → ℕ) (C k : ℕ), ShortProducts price C k →
      ∀ u : Bits S.bits, S.bits ≤ S.work price (S.unpack u) ∧
        (S.work price (S.unpack u) : ℝ) ≤ allowance N d C k c β := by
  refine ⟨saving_bounds.1, ?_⟩
  intro N d inst hn c hc hd β S
  exact ⟨witnesses hn hc hd β, short_calls hn hc hd β,
    fun _ _ _ hp u ↦ total_work hn hc hd β hp (S.unpack u)⟩

/-- Instantiating the primitive. The work counts the costs reported by
the actual calls to E on the two arrays supplied by the reduction. -/
theorem batched_hamming_engine {N d C k : ℕ} [NeZero N] {c : ℝ}
    (hn : 2 ≤ N) (hc : 1 ≤ c) (hd : d = ⌈c * Real.logb 2 N⌉₊) (β : ℝ)
    (E : Engine) {price : ℕ → ℕ → ℕ} (he : E.Priced price) (hp : ShortProducts price C k)
    (X Y : Data N d) :
    let S := plan hn hc d β
    chance (fun u ↦ Failure X Y (S.execute E X Y u).1) ≤ (N:ℝ)^(-β) ∧
    ∀ u, S.bits ≤ (S.execute E X Y u).2 ∧
      ((S.execute E X Y u).2 : ℝ) ≤ allowance N d C k c β := by
  intro S
  constructor
  · simp only [Schedule.execute_eq]
    exact witnesses hn hc hd β X Y
  · intro u
    have hr := (plan_bounds hn hc hd β).2.2.2.1
    obtain ⟨hl,hu⟩ := S.execute_work E X Y he hr u (short_calls hn hc hd β (S.unpack u))
    exact ⟨hl, (Nat.cast_le.mpr hu).trans (total_work hn hc hd β hp (S.unpack u)).2⟩

end SparseCounting
