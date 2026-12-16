import SparseCounting.NearDecode

/-!
# Simultaneous exact witnesses

A single sequence of random draws serves every query, threshold, and
database group. Independence is needed only along the repetition axis.
-/

noncomputable section
open Finset
namespace SparseCounting.Nearest
open Expansion

structure Schedule (N d : ℕ) where
  g : ℕ
  h : ℕ
  [gp : NeZero g]
  [hp : NeZero h]
  cap : N ≤ g*h
  r : ℕ
  B : Program 2 d

attribute [instance] Schedule.gp Schedule.hp

variable {N d : ℕ} [NeZero N]

abbrev Data (N d : ℕ) := Fin N → Bits d

def Failure (X Y : Data N d) (answer : Fin N → Fin N) : Prop :=
  ∃ i, ¬ Optimal (X i) Y (answer i)

namespace Schedule

variable (S : Schedule N d)

abbrev Tape := Fin S.r → Trial S.B S.g

def bits := S.r * (S.B.coins.seed + 6*S.g)

omit [NeZero N] in
theorem tape_card : Fintype.card S.Tape = 2^S.bits := by
  simp only [Tape, Trial, Bits, Masks, Mask, K, bits, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card, ← pow_mul, ← pow_add]
  rw [Nat.mul_comm S.r, Nat.mul_comm S.g]

/-- One product for each query block, threshold, mask and trial. -/
def decisions (X Y : Data N d) (w : S.Tape) (i : Fin N) : Decisions S.h d :=
  let a := locate S.cap i
  fun b t ↦ vote fun k ↦ test S.B (padded X a.1) (padded Y) a.2 b t (w k)

def solve (X Y : Data N d) (w : S.Tape) : Fin N → Fin N :=
  if S.g = 1 then fun i ↦ scan (X i) Y
  else fun i ↦ decode S.g (X i) Y (S.decisions X Y w i)

def risk (X Y : Data N d) := chance (fun w ↦ Failure X Y (S.solve X Y w))

theorem direct (hg : S.g = 1) (X Y : Data N d) : S.risk X Y = 0 := by
  apply chance_false
  rintro w ⟨i,hi⟩
  rw [solve, ite_eq_left hg] at hi
  exact hi (scan_spec _ _)

def wrong (X Y : Data N d) (a : Fin N × Fin S.h × Fin (d+1)) (w : S.Tape) : Prop :=
  S.decisions X Y w a.1 a.2.1 a.2.2 ≠ hit (X a.1) (padded Y a.2.1 : Fin S.g → Bits d) a.2.2

theorem decision_error (ha : Accurate S.B S.g) (X Y : Data N d)
    (a : Fin N × Fin S.h × Fin (d+1)) : chance (S.wrong X Y a) ≤ 1 / 2^S.r := by
  let u := locate S.cap a.1
  have he := test_error S.B (NeZero.pos S.g) ha (padded X u.1) (padded Y) u.2 a.2.1 a.2.2
  have hx : (padded X u.1 u.2) = X a.1 := congrArg X (index_locate S.cap a.1)
  rw [hx] at he
  exact amplify (r := S.r) (test S.B (padded X u.1) (padded Y) u.2 a.2.1 a.2.2) _ he

theorem risk_bound (ha : Accurate S.B S.g) (X Y : Data N d) :
    S.risk X Y ≤ (N:ℝ) * (S.h * (d+1:ℝ)) / 2^S.r := by
  by_cases hg : S.g = 1
  · rw [S.direct hg]
    positivity
  refine le_trans ?_ ((chance_exists_le (S.wrong X Y) (S.decision_error ha X Y)).trans_eq
    (by simp [div_eq_mul_inv]))
  apply chance_mono
  rintro w ⟨i,hi⟩
  by_contra hn
  rw [solve, ite_eq_right hg] at hi
  apply hi
  exact decode_spec (S.cap.trans_eq (Nat.mul_comm _ _)) _ _ _ fun b t ↦
    Classical.byContradiction fun he ↦ hn ⟨(i,b,t),he⟩

end Schedule
end SparseCounting.Nearest
