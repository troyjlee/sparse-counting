import SparseCounting.ShortCost

/-!
# Short rectangular matrix multiplication over any commutative ring

The address maps use binary parities. All coefficients and matrix
entries use the supplied ring, with no restrictions on characteristic
or cardinality. The binary specialization supplies the Hamming engine.
-/

noncomputable section
namespace SparseCounting.Short

def price (h R : ℕ) :=
  if 0 < h ∧ R ≤ 4^depth h then work (depth h) else 2*h^2*(R+1)

variable {K : Type*} [CommRing K] {h : ℕ} {ι : Type*} [Fintype ι]

/-- Evaluate the product and report its cost in the finite table model.
The short branch is chosen solely from the dimensions. -/
def multiply (A : Matrix (Fin h) ι K) (B : Matrix ι (Fin h) K) :
    Matrix (Fin h) (Fin h) K × ℕ :=
  (if good : 0 < h ∧ Fintype.card ι ≤ 4^depth h then fast good.1 good.2 A B
   else A * B, price h (Fintype.card ι))

theorem multiply_eq (A : Matrix (Fin h) ι K) (B : Matrix ι (Fin h) K) :
    (multiply A B).1 = A * B := by
  simp only [multiply]
  split
  · exact fast_eq _ _ _ _
  · rfl

/-- Specialize the same algorithm to the binary field for nearest neighbors. -/
def engine : Nearest.Engine where
  multiply := multiply
  correct := multiply_eq

theorem priced : engine.Priced price := by
  intro h ι fi A B _ _
  exact le_rfl

theorem price_bound : Nearest.ShortProducts price constant 6 := by
  intro h R hh hw
  have he := width_room hh hw
  rw [middle_card] at he
  rw [price,ite_eq_left (And.intro hh he)]
  exact final_cost hh

end SparseCounting.Short

namespace SparseCounting
/-- For inner width w ≤ h^0.172, encoded exactly as w^250 ≤ h^43,
the same work bound holds over every commutative ring. Each ring
operation costs one unit, independent of the coefficient size. -/
theorem short_ring_products {K : Type*} [CommRing K] {h : ℕ} {ι : Type*} [Fintype ι]
    (hh : 0 < h) (hw : (Fintype.card ι)^250 ≤ h^43)
    (A : Matrix (Fin h) ι K) (B : Matrix ι (Fin h) K) :
    (Short.multiply A B).1 = A * B ∧
    (Short.multiply A B).2 ≤ Short.constant * (Nat.clog 2 h + 1)^6 * h^2 := by
  refine ⟨Short.multiply_eq A B, ?_⟩
  change Short.price h (Fintype.card ι) ≤ _
  have he := Short.width_172 hh hw
  rw [Short.middle_card] at he
  rw [Short.price,ite_eq_left (And.intro hh he)]
  exact Short.final_cost hh

open Nearest

/-- The binary case used for parity tests. -/
theorem short_binary_products {h : ℕ} {ι : Type} [Fintype ι] (hh : 0 < h)
    (hw : (Fintype.card ι)^250 ≤ h^43) (A : Matrix (Fin h) ι K) (B : Matrix ι (Fin h) K) :
    (Short.engine.multiply A B).1 = A * B ∧
    (Short.engine.multiply A B).2 ≤ Short.constant * (Nat.clog 2 h + 1)^6 * h^2 :=
  short_ring_products hh hw A B

/-- Corollary 10 in the finite tabulation model. Every product is
computed by the binary engine and the bound holds for every tape.
There are no hypotheses on an external multiplication algorithm. -/
theorem batched_hamming_time {N d : ℕ} [NeZero N] {c : ℝ}
    (hn : 2 ≤ N) (hc : 1 ≤ c) (hd : d = ⌈c * Real.logb 2 N⌉₊) (β : ℝ)
    (X Y : Data N d) :
    let S := plan hn hc d β
    let run := S.execute Short.engine X Y
    0 < saving ∧ chance (fun u ↦ Failure X Y (run u).1) ≤ (N:ℝ)^(-β) ∧
    ∀ u, S.bits ≤ (run u).2 ∧
      ((run u).2 : ℝ) ≤ 640 * ((Short.constant:ℝ)+1) * ((⌈β⌉₊:ℝ)+3) *
        (N:ℝ)^((2:ℝ)-saving/c) * ((d:ℝ)+1)^9 :=
  ⟨saving_bounds.1, batched_hamming_engine hn hc hd β Short.engine
    Short.priced Short.price_bound X Y⟩

end SparseCounting
