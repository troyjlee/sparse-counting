import SparseCounting.ShortTile

/-!
# Fitting the short rectangular shape

Take r = ceil(log base 3125 of h), so m = 5(r+1). The loss from
selecting one layer and two projections costs only 8(m+1) tiles on
each axis. At r = 0 the construction includes a single pair
of empty inner words, sufficient for height one.
-/

noncomputable section
open Finset
namespace SparseCounting.Short

def depth (h : ℕ) := Nat.clog 3125 h
def tiles (r : ℕ) := 8 * (spanBits r + 1)

theorem envelope (r : ℕ) : 5^spanBits r = 3125 * 3125^r := by
  rw [spanBits,pow_mul,pow_succ']
  rfl

variable {h R : ℕ}

theorem depth_bounds (hh : 0 < h) :
    h ≤ 3125^depth h ∧ 3125^depth h ≤ 3125*h ∧ depth h ≤ Nat.clog 2 h := by
  refine ⟨Nat.le_pow_clog (by decide) _, ?_, Nat.clog_anti_left (by decide) (by decide)⟩
  by_cases h1 : 1 < h
  · have hp : 0 < depth h := Nat.clog_pos (by decide) h1
    have hu : 3125^(depth h).pred < h := Nat.pow_pred_clog_lt_self (by decide) h1
    exact (show 3125^depth h = 3125 * 3125^(depth h).pred by
      rw [← pow_succ', show (depth h).pred + 1 = depth h from Nat.succ_pred_eq_of_pos hp]).le.trans (Nat.mul_le_mul_left _ hu.le)
  · have : h = 1 := by omega
    simp [this,depth]

theorem size_bounds (hh : 0 < h) :
    h ≤ tiles (depth h) * Fintype.card (Edge (layout (depth h))) ∧
    5^spanBits (depth h) ≤ 3125^2*h ∧
    spanBits (depth h)+1 ≤ 6*(Nat.clog 2 h + 1) := by
  obtain ⟨hl,hu,hd⟩ := depth_bounds hh
  refine ⟨le_trans ?_ (edge_capacity (depth h)), ?_, ?_⟩
  · rw [envelope]
    exact hl.trans (Nat.le_mul_of_pos_left _ (by decide))
  · rw [envelope, sq, mul_assoc]
    exact Nat.mul_le_mul_left _ hu
  · unfold spanBits; omega

theorem width_room (hh : 0 < h) (hw : R^8 ≤ h) :
    R ≤ Fintype.card (Middle (depth h)) := by
  rw [middle_card]
  apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact (hw.trans (depth_bounds hh).1).trans (Nat.pow_le_pow_left (by decide) _)

/-- The same construction covers the full 0.172 exponent.
The engine itself tests only the rounded capacity. -/
theorem width_172 (hh : 0 < h) (hw : R^250 ≤ h^43) :
    R ≤ Fintype.card (Middle (depth h)) := by
  rw [middle_card]
  apply (Nat.pow_le_pow_iff_left (by decide : 250 ≠ 0)).mp
  have hi : 3125^43 ≤ 4^250 := by decide
  refine (hw.trans (Nat.pow_le_pow_left (depth_bounds hh).1 43)).trans ?_
  rw [← pow_mul, Nat.mul_comm (depth h) 43, pow_mul,
    ← pow_mul 4, Nat.mul_comm (depth h) 250, pow_mul]
  exact Nat.pow_le_pow_left hi _

variable {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]

def fast (hh : 0 < h) (hw : Fintype.card ι ≤ 4^depth h) :
    Matrix (Fin h) ι K → Matrix ι (Fin h) K → Matrix (Fin h) (Fin h) K :=
  let e : Fin h ↪ Fin (tiles (depth h)) × Edge (layout (depth h)) :=
    place (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; exact (size_bounds hh).1)
  tiled (layout (depth h)) e (place (by rw [middle_card]; exact hw))

theorem fast_eq (hh : 0 < h) (hw : Fintype.card ι ≤ 4^depth h)
    (A : Matrix (Fin h) ι K) (B : Matrix ι (Fin h) K) : fast hh hw A B = A * B :=
  tiled_eq _ _ _ _ _

end SparseCounting.Short
