import SparseCounting.NearBudget

/-!
# Work for the batched algorithm

The price of one short matrix product is a parameter. The other charges
are for the binary decoding and expansion, mask bits, feature and
aggregation loops, votes, search in the decision table and final scans.
A product of height h has h rows and h columns of output.
-/

noncomputable section
open Finset
namespace SparseCounting.Nearest

/-- A charge for multiplying h by R and R by h over the binary field.
Only the range R ≤ h^(1/8) is needed. -/
def ShortProducts (price : ℕ → ℕ → ℕ) (C k : ℕ) : Prop :=
  ∀ h R, 0 < h → R^8 ≤ h → price h R ≤ C * (Nat.clog 2 h + 1)^k * h^2

variable {N d g h C k A R : ℕ} {price : ℕ → ℕ → ℕ}

/-- Allow cubic work in the source and expansion charge for mixed
radix arithmetic. Every feature evaluation scans at most d coordinates.
The factor six counts masks and g counts the query blocks. -/
def roundWork (price : ℕ → ℕ → ℕ) (d g h A R : ℕ) :=
  1 + A^3 + 6*g + 6*(d+1) *
    (4*g*h*(R+1)*(d+1) + g*price h R + g*h^2)

namespace Schedule

variable (S : Schedule N d)

def work (price : ℕ → ℕ → ℕ) (w : S.Tape) :=
  if S.g = 1 then N^2 * (d+1)
  else N*(S.g+S.h)*(d+1) + ∑ i, roundWork price d S.g S.h
    (charge S.B (w i).1) (width S.B (w i).1)

/-- Every matrix call, indexed by the repetition, threshold, mask,
and query block. The inner dimension depends only on the repetition. -/
abbrev Calls := Fin S.r × Fin (d+1) × Fin 6 × Fin S.g

theorem call_count : Fintype.card S.Calls = S.r * ((d+1) * (6*S.g)) := by
  simp [Calls]

theorem bits_le_work (hr : S.g = 1 → S.r = 0) (price : ℕ → ℕ → ℕ) (w : S.Tape) :
    S.bits ≤ S.work price w := by
  by_cases hg : S.g = 1
  · simp [bits, hr hg]
  rw [work, ite_eq_right hg]
  apply le_trans _ (Nat.le_add_left _ _)
  rw [show S.bits = ∑ _ : Fin S.r, (S.B.coins.seed + 6*S.g) by simp [bits]]
  refine sum_le_sum fun i _ ↦ ?_
  have hi : S.B.coins.seed ≤ charge S.B (w i).1 :=
    S.B.coins.seed_le.trans (Nat.le_add_right _ _)
  have hu := hi.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  unfold roundWork
  omega

end Schedule

theorem price_le (hp : ShortProducts price C k) (hh : 0 < h) (hd : h ≤ 2^d)
    (hw : R^8 ≤ h) : price h R ≤ (C+1)*(d+1)^(k+1)*h^2 := by
  have hl : Nat.clog 2 h ≤ d := Nat.clog_le_of_le_pow hd
  refine (hp h R hh hw).trans (Nat.mul_le_mul_right _ ?_)
  exact Nat.mul_le_mul (Nat.le_succ _) ((Nat.pow_le_pow_left (Nat.add_le_add_right hl 1) k).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))

theorem round_le (hp : ShortProducts price C k) (hg : 0 < g) (hh : 0 < h) (hgh : g ≤ h)
    (hd : h ≤ 2^d) (ha : A^3 ≤ h) (hw : R^8 ≤ h) :
    roundWork price d g h A R ≤ 80*(C+1)*(d+1)^(k+2)*(g*h^2) := by
  let q := (C+1)*(d+1)^(k+1)
  let V := g*h^2
  have hq : d+1 ≤ q := (Nat.le_self_pow (Nat.succ_ne_zero k) (d+1)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos C))
  have hv : h ≤ V := (Nat.le_self_pow (by decide : 2 ≠ 0) h).trans (Nat.le_mul_of_pos_left _ hg)
  have hv' : V ≤ q*V := Nat.le_mul_of_pos_left _ (by omega)
  have hx : R+1 ≤ 2*h := by
    have := (Nat.le_self_pow (by decide : 8 ≠ 0) R).trans hw
    omega
  have hf : 4*g*h*(R+1)*(d+1) ≤ 8*(q*V) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) hq).trans_eq ?_
    unfold V; ring
  have hm : g*price h R ≤ q*V := (Nat.mul_le_mul_left g (price_le hp hh hd hw)).trans_eq
    (by unfold q V; ring)
  have hi : 4*g*h*(R+1)*(d+1) + g*price h R + g*h^2 ≤ 10*(q*V) := by
    change _ + V ≤ _
    omega
  have he : 1 + A^3 + 6*g ≤ 8*(d+1)*(q*V) := by
    have hb : q*V ≤ (d+1)*(q*V) := Nat.le_mul_of_pos_left _ (Nat.succ_pos d)
    rw [mul_assoc]
    omega
  unfold roundWork
  refine (Nat.add_le_add he (Nat.mul_le_mul_left _ hi)).trans ?_
  rw [pow_succ _ (k+1)]
  unfold q V
  nlinarith only [Nat.zero_le ((C+1)*(d+1)^(k+1)*(d+1)*(g*h^2))]

theorem scan_le (cap : N ≤ g*h) (hg : g ≤ h) :
    N*(g+h)*(d+1) ≤ 80*(C+1)*(d+1)^(k+2)*(g*h^2) := by
  calc
    _ ≤ g*h*(h+h)*(d+1) := by gcongr
    _ = 2*(d+1)*(g*h^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
      (Nat.le_self_pow (by omega) _))

theorem work_le (S : Schedule N d) (hp : ShortProducts price C k) (hgh : S.g ≤ S.h)
    (hd : S.h ≤ 2^d) (hw : S.g ≠ 1 → Fits S.B S.h) (w : S.Tape) :
    S.work price w ≤ (S.r+1) * (80*(C+1)*(d+1)^(k+2)*(S.g*S.h^2)) := by
  have hs := scan_le (C := C) (k := k) (d := d) S.cap hgh
  rw [Schedule.work, add_mul, one_mul, add_comm (S.r * _) _]
  split
  next hg =>
    have hn := S.cap
    rw [hg, one_mul] at hn
    rw [sq]
    exact le_add_right (le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left N (by omega : N ≤ S.g+S.h))) hs)
  next hg =>
    refine Nat.add_le_add hs ?_
    refine (sum_le_sum (s := univ) fun i _ ↦ round_le hp (NeZero.pos S.g)
      (NeZero.pos S.h) hgh hd (hw hg (w i).1).1 (hw hg (w i).1).2).trans_eq ?_
    simp

end SparseCounting.Nearest
