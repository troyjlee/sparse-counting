import SparseCounting.ShortBlockCircuit

/-!
# Short matrix products with a bound on the number of ring operations

The circuit charges for additions and multiplications. The wiring
depends only on the shape, so index computation is absent here.
The separate finite table bound in ShortProducts includes setup.
-/

noncomputable section
namespace SparseCounting.Short.Circuit

def gates (r : ℕ) := (tiles r)^2 * (arithmetic (spanBits r) * perOp (4*spanBits r))

theorem gates_le (r : ℕ) :
    gates r ≤ 327680 * (spanBits r+1)^5 * (5^spanBits r)^2 := by
  let m := spanBits r
  have ha : arithmetic m ≤ 160*(m+1)*25^m :=
    (arithmetic_le _).trans (Nat.mul_le_mul_right _ (by omega))
  have hp : perOp (4*m) ≤ 32*(m+1)^2 := by
    refine (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
      (show 4*m+1 ≤ 4*(m+1) by omega) 2)).trans_eq ?_
    ring
  refine (Nat.mul_le_mul_left ((tiles r)^2) (Nat.mul_le_mul ha hp)).trans_eq ?_
  rw [← pow_mul 5,Nat.mul_comm (spanBits r),pow_mul]
  unfold tiles m
  ring

def constant := 327680 * 6^5 * (3125^2)^2

theorem final_gates {h : ℕ} (hh : 0 < h) :
    gates (depth h) ≤ constant * (Nat.clog 2 h + 1)^5 * h^2 := by
  obtain ⟨_,hs,hm⟩ := size_bounds hh
  refine (gates_le _).trans ?_
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 5))
    (Nat.pow_le_pow_left hs 2)).trans_eq ?_
  rw [mul_pow,mul_pow]
  unfold constant
  ring

abbrev Inputs (R : Type*) (h : ℕ) (ι : Type*) :=
  Matrix (Fin h) ι R × Matrix ι (Fin h) R

end SparseCounting.Short.Circuit

namespace SparseCounting
open Short Short.Circuit

/-- One fan-in two circuit computes every entry of the product on all pairs
of input matrices. The width condition is w ≤ h^0.172 in integer form.
Only additions and multiplications count as gates. -/
theorem short_ring_circuit (R : Type*) [CommRing R] {h : ℕ} {ι : Type*} [Fintype ι]
    (hh : 0 < h) (hw : (Fintype.card ι)^250 ≤ h^43) :
    Builds (Circuit.entries (fun x : Inputs R h ι ↦ x.1) ∪
            Circuit.entries (fun x : Inputs R h ι ↦ x.2))
      (Circuit.entries (fun x : Inputs R h ι ↦ x.1 * x.2))
      (Circuit.constant * (Nat.clog 2 h + 1)^5 * h^2) := by
  let e : Fin h ↪ Fin (tiles (depth h)) × Edge (layout (depth h)) :=
    place (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; exact (size_bounds hh).1)
  let b : ι ↪ Middle (depth h) := place (width_172 hh hw)
  apply Builds.weaken _ (final_gates hh)
  refine tiles_build (layout (depth h)) e b
    (fun x : Inputs R h ι ↦ x.1) (fun x : Inputs R h ι ↦ x.2) ?_ ?_
  · exact fun i j ↦ Or.inl (Or.inl (in_entries _ i j))
  · exact fun i j ↦ Or.inl (Or.inr (in_entries _ i j))

end SparseCounting
