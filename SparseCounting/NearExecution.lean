import SparseCounting.NearPlan

/-!
# Running the reduction with a matrix multiplication routine

Tabulate all rectangular products before decoding. Each call supplies
its output and its own work count. Only the costs of calls actually
made enter the final sum, with no assumption on larger widths.
-/

noncomputable section
open Finset
namespace SparseCounting.Nearest

/-- Interface for an exact multiplication routine over the binary field.
The middle index type is the finite list of features of the current draw. -/
structure Engine where
  multiply {h : ℕ} {ι : Type} [Fintype ι] :
    Matrix (Fin h) ι K → Matrix ι (Fin h) K → Matrix (Fin h) (Fin h) K × ℕ
  correct : ∀ {h : ℕ} {ι : Type} [Fintype ι] (U : Matrix (Fin h) ι K) (V : Matrix ι (Fin h) K),
    (multiply U V).1 = U * V

def Engine.Priced (E : Engine) (price : ℕ → ℕ → ℕ) : Prop :=
  ∀ {h : ℕ} {ι : Type} [Fintype ι] (U : Matrix (Fin h) ι K) (V : Matrix ι (Fin h) K),
    0 < h → (Fintype.card ι)^8 ≤ h → (E.multiply U V).2 ≤ price h (Fintype.card ι)

namespace Schedule

variable {N d : ℕ} (S : Schedule N d)

def inner (w : S.Tape) (a : S.Calls) := width S.B (w a.1).1

theorem price_sum (hr : S.g = 1 → S.r = 0) (w : S.Tape) (price : ℕ → ℕ → ℕ) :
    S.work price w = S.work (fun _ _ ↦ 0) w + ∑ a, price S.h (S.inner w a) := by
  unfold work
  split
  next hg =>
    have he : IsEmpty S.Calls := ⟨fun a ↦ (Nat.not_lt_zero _) (a.1.isLt.trans_eq (hr hg))⟩
    simp
  next =>
    rw [add_assoc, Fintype.sum_prod_type, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [Fintype.card_prod, inner, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, roundWork]
    ring

variable [NeZero N] (E : Engine) (X Y : Data N d)

/-- One call for each repetition, threshold, mask and query block,
in that order. The right array sums the masked database features. -/
def call (w : S.Tape) (a : S.Calls) : Matrix (Fin S.h) (Fin S.h) K × ℕ :=
  let P := sample S.B (w a.1).1
  let ξ := (w a.1).2 a.2.2.1
  E.multiply (Matrix.of fun i s ↦ left P a.2.1 (padded X a.2.2.2 i) s)
    (Matrix.of fun s b ↦ sketch ξ (fun j ↦ right P s (padded Y b j)))

/-- Read the buffered products without further multiplication calls. -/
def recover (M : S.Calls → Matrix (Fin S.h) (Fin S.h) K) (i : Fin N) : Fin N :=
  if S.g = 1 then scan (X i) Y
  else
    let u := locate S.cap i
    decode S.g (X i) Y fun b t ↦ vote fun j ↦ ∃ k,
      M (j,t,k,u.1) u.2 b ≠ 0

def execute (u : Bits S.bits) : (Fin N → Fin N) × ℕ :=
  let w := S.unpack u
  let M := S.call E X Y w
  (S.recover X Y (fun a ↦ (M a).1), S.work (fun _ _ ↦ 0) w + ∑ a, (M a).2)

theorem execute_eq (u : Bits S.bits) :
    (S.execute E X Y u).1 = S.run X Y u := by
  funext i
  simp only [execute, recover, run, solve, call, Engine.correct]
  split <;> rfl

theorem execute_work {price : ℕ → ℕ → ℕ} (hp : E.Priced price)
    (hr : S.g = 1 → S.r = 0) (u : Bits S.bits)
    (hs : ∀ a, S.inner (S.unpack u) a ^ 8 ≤ S.h) :
    S.bits ≤ (S.execute E X Y u).2 ∧ (S.execute E X Y u).2 ≤ S.work price (S.unpack u) := by
  constructor
  · exact (S.bits_le_work hr _ _).trans (Nat.le_add_right _ _)
  · rw [S.price_sum hr]
    exact Nat.add_le_add_left (sum_le_sum fun a _ ↦ hp _ _ (NeZero.pos S.h) (hs a)) _

end Schedule
end SparseCounting.Nearest
