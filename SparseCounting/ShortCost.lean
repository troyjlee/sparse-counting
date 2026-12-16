import SparseCounting.ShortStorage

/-!
# Pricing the short product over a commutative ring

Use the tabulation model of the counting and search programs. Each
address visit or polynomial operation receives a cubic allowance in
the word length. This covers ring operations in the convolution, scans of the
binary parity rows, and indexing words with O(m) bits. The charge
is independent of the representation of a ring element.
-/

noncomputable section
open Finset
namespace SparseCounting.Short

/-- The two kinds of exhaustive visits in building a projection. -/
theorem visits_card (m n : ℕ) (D : Finset (Pattern m)) :
    visits m n #D =
      Fintype.card (Fin n × Vec m × ↥D × Vec m) +
      Fintype.card (↥D × Vec n × Vec m) := by
  simp only [visits, Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,vec_card,mul_assoc]

def arithmetic (m : ℕ) :=
  2 * operations (Fintype.card In) (Fintype.card Out) m +
    (Fintype.card Out)^m + operations (Fintype.card Out) (Fintype.card Out) m

theorem arithmetic_le (m : ℕ) : arithmetic m ≤ (150*m+4)*25^m := by
  rw [arithmetic,sweep_alphabets.1,sweep_alphabets.2]
  have ha := operations_bound (by decide : 16 ≤ 25) (le_refl 25) m
  have hb := operations_bound (le_refl 25) (le_refl 25) m
  refine (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ ha) _) hb).trans_eq ?_
  ring

def unitWork (m : ℕ) := 1024*(m+1)^3

theorem unit_bounds (m : ℕ) :
    (∑ t : Fin (4*m+1), 2 * Fintype.card (Fin (t.val+1))) ≤ unitWork m ∧
    m*m + 4*m + 1 ≤ unitWork m := by
  unfold unitWork
  constructor
  · refine (convolution_ops _).trans ?_
    nlinarith [Nat.zero_le (m^3)]
  · nlinarith [Nat.zero_le (m^3)]

def work (r : ℕ) :=
  (setup r + (tiles r)^2 * (movement r + arithmetic (spanBits r))) * unitWork (spanBits r)

theorem visits_bound (r : ℕ) :
    setup r + (tiles r)^2 * (movement r + arithmetic (spanBits r)) ≤
      11000*(spanBits r+1)^3 * 25^spanBits r := by
  let m := spanBits r
  have h1 : setup r ≤ 3*(m+1)*25^m :=
    (setup_le r).trans (Nat.mul_le_mul_right _ (by unfold m; omega))
  have h2 : movement r + arithmetic m ≤ 160*(m+1)*25^m := by
    refine (Nat.add_le_add (movement_le r) (arithmetic_le m)).trans ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have h3 : 3*(m+1)*25^m ≤ 3*(m+1)^3*25^m :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 3 ≠ 0) _))
  refine (Nat.add_le_add (h1.trans h3) (Nat.mul_le_mul_left _ h2)).trans ?_
  calc
    _ = 10243*(m+1)^3*25^m := by unfold tiles m; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem work_le (r : ℕ) :
    work r ≤ (11000*1024)*(spanBits r+1)^6 * (5^spanBits r)^2 := by
  rw [work]
  refine (Nat.mul_le_mul_right _ (visits_bound r)).trans_eq ?_
  rw [← pow_mul 5, Nat.mul_comm (spanBits r), pow_mul]
  unfold unitWork
  ring

/-- A uniform, unoptimized leading constant. -/
def constant := (11000*1024) * 6^6 * (3125^2)^2

theorem final_cost {h : ℕ} (hh : 0 < h) :
    work (depth h) ≤ constant * (Nat.clog 2 h + 1)^6 * h^2 := by
  obtain ⟨_,hs,hm⟩ := size_bounds hh
  refine (work_le _).trans ?_
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 6))
    (Nat.pow_le_pow_left hs 2)).trans_eq ?_
  rw [mul_pow,mul_pow]
  unfold constant
  ring

end SparseCounting.Short
