import SparseCounting.ShortScale
import SparseCounting.ShortDegree

/-!
# Bounds for all dense and sparse arrays

The outside indices inject into words over the five-symbol output
alphabet. In particular the dense answer has at most 25^m entries.
The addressing tables are built once, before reading the two buffers.
-/

noncomputable section
open Finset
namespace SparseCounting.Short

theorem slot_card : Fintype.card Slot = 5 := by simp [Slot, Cell, F, ZMod.card]
theorem pattern_card (m : ℕ) : Fintype.card (Pattern m) = 3^m := by
  simp [Pattern, Word, F, ZMod.card]

variable {m c r : ℕ}

def address (L : Packing m r c) (i : Edge L) : Word m Slot :=
  fun k ↦ node (i.1.val k) (L.addr i k)

theorem address_row (L : Packing m r c) (i : Edge L) :
    (fun k ↦ tag (address L i k)) = i.1.val := by
  funext k
  unfold address
  cases i.1.val k <;> rfl

theorem address_col (L : Packing m r c) (i : Edge L) :
    (fun k ↦ col (address L i k)) = L.addr i := by
  funext k
  unfold address
  cases he : i.1.val k with
  | none => exact ((outer_iff _ _).mp (L.addr_spec i).1 k he).symm
  | some a => rfl

theorem edge_bound (L : Packing m r c) : Fintype.card (Edge L) ≤ 5^m := by
  have hi : Function.Injective (address L) := by
    intro i j h
    apply Prod.ext
    · apply Subtype.ext
      rw [← address_row L i, ← address_row L j, h]
    · rw [← (L.addr_spec i).2, ← (L.addr_spec j).2, ← address_col L i,
        ← address_col L j, h]
  refine (Fintype.card_le_of_injective _ hi).trans_eq ?_
  rw [Fintype.card_fun,Fintype.card_fin,slot_card]

/-- For a family of s patterns, each of n greedy rounds tests every
m-bit candidate on all patterns and all m-bit vectors. The final pass
records a representative or a missing mark for every pattern and label. -/
def visits (m n s : ℕ) := n * (2^m * s * 2^m) + s * 2^n * 2^m

theorem visits_le (D : Finset (Pattern m)) {n : ℕ} (hn : n ≤ m) :
    visits m n #D ≤ (m+1) * 25^m := by
  have hd := (card_le_univ D).trans_eq (pattern_card m)
  unfold visits
  rw [add_mul, one_mul]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul hn
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)).trans ?_
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  · refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd
      (Nat.pow_le_pow_right (by decide : 0 < 2) hn))).trans ?_
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _

def setup (r : ℕ) :=
  let m := spanBits r
  let D := layer m (r+1)
  let E := retained D holes r
  3^m + visits m r #D + visits m (sideBits r) #E

theorem setup_le (r : ℕ) : setup r ≤ (2*spanBits r+3)*25^spanBits r := by
  let D := layer (spanBits r) (r+1)
  have hi := visits_le D (n := r) (by unfold spanBits; omega)
  have ho := visits_le (retained D holes r) (n := sideBits r) (by unfold sideBits spanBits; omega)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left (by decide : 3 ≤ 25) _) hi)
    ho).trans_eq ?_
  ring

/-- Initialize both padded inputs, read them into the paired buffers,
and extract the dense result from the output coefficient array. -/
def movement (r : ℕ) :=
  let n := Fintype.card (Edge (layout r))
  2 * (n * Fintype.card (Middle r)) + 2 * 16^spanBits r + 25^spanBits r + n^2

theorem movement_le (r : ℕ) : movement r ≤ 6 * 25^spanBits r := by
  let e := Fintype.card (Edge (layout r))
  have he : e ≤ 5^spanBits r := edge_bound _
  have hu : e * Fintype.card (Middle r) ≤ 25^spanBits r := by
    rw [middle_card]
    have hr : r ≤ spanBits r := by unfold spanBits; omega
    refine (Nat.mul_le_mul he (Nat.pow_le_pow_right (by decide : 0 < 4) hr)).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have hv : e^2 ≤ 25^spanBits r := by
    rw [sq]
    refine (Nat.mul_le_mul he he).trans_eq ?_
    rw [← mul_pow]
    rfl
  have hw := Nat.pow_le_pow_left (by decide : 16 ≤ 25) (spanBits r)
  change 2 * (e * Fintype.card (Middle r)) + 2 * 16^spanBits r + 25^spanBits r + e^2 ≤ _
  omega

end SparseCounting.Short
