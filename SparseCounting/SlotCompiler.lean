import SparseCounting.RegisterScan
import SparseCounting.Residue

/-!
# Compiling a dyadic slot

Mask every unprocessed block by zero wires. The partial register then
computes a slot of the very same layout. The exact residue theorem bounds
its collected size even if the temporary product is much larger.
-/

noncomputable section
open Finset
namespace SparseCounting.Expansion

variable {n k T p r : ℕ} [hp : Fact p.Prime]

def cap (T q : ℕ) := 2 ^ ((Nat.log 2 T + 4100) * (q-1))

def treeSize (k : ℕ) := 2^k * (3 + 2*k)

theorem cap_pos (T q : ℕ) : 0 < cap T q := by unfold cap; positivity

structure Compiler (p T n r : ℕ) [Fact p.Prime] {k : ℕ} (A : Layout k) where
  code : (Fin (2^k) → Option (Fin n)) → A.plan.Slot → Tree n
  zero : ∀ j z, A.value (fun _ ↦ (none : Option (Fin n))) j z = 0
  valid : ∀ u j, (code u j).Safe (ZMod p) (p^r) (2 * cap T (p^r)) ∧
    (code u j).nodes ≤ treeSize k ∧ ∀ z, (code u j).val z = A.value u j z

theorem fits_value {A : Layout k} (hv : Layout.Valid p T A)
    (u : Fin (2^k) → Option (Fin n)) (j : A.plan.Slot) :
    Tree.Fits (ZMod p) (p^r) (2 * cap T (p^r)) (A.value u j) := by
  intro t
  have hd : HasDigits p (fun w ↦ (Nat.log 2 T + 4098) * w) (A.value u j) :=
    fun a ↦ ((hv u j).2 a).mono le_rfl
      (Nat.pow_le_pow_right (by decide) (budget_le T k _))
  obtain ⟨I,fi,c,v,hi,_,he⟩ := residue_indicator hd r t.val
  refine ⟨I,fi,c,v,hi.trans (Nat.le_mul_of_pos_left _ (by decide)),?_,?_⟩
  · exact fun i ↦ by simpa using card_le_univ (v i)
  · simpa only [delta, Nat.mod_eq_of_lt t.isLt] using he

namespace Compiler

def leaf (hk : 2^k ≤ T) : Compiler p T n r (Layout.leaf k) where
  code u _ := Tree.scan id (fun i ↦ Tree.input (u i))
  zero _ _ := by change (∑ _ : Fin (2^k), 0) = (0 : ℕ); simp
  valid u j := by
    have hs : 2 ≤ 2 * cap T (p^r) := Nat.le_mul_of_pos_right _ (cap_pos _ _)
    have h := Tree.scan_spec (K := ZMod p) (q := p^r) (f := id)
      (fun i ↦ Tree.input (u i)) (B := 1) hs (fun x ↦ Nat.mod_mod _ _)
      (fun _ ↦ Tree.safe_input hs _) (fun _ ↦ le_rfl) (by
        intro S
        let w i := if i ∈ S then u i else none
        have hval : (fun z ↦ ∑ i ∈ S, wire (u i) z) = (Layout.leaf k).value w j := by
          funext z
          change _ = ∑ i, wire (w i) z
          rw [← univ_inter S, ← filter_mem_eq_inter, sum_filter]
          refine sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ S <;> simp [w, hi, wire]
        exact hval.symm ▸ fits_value (r := r) (Layout.valid_leaf hk) w j)
    refine ⟨h.1, h.2.1.trans ?_, h.2.2⟩
    rw [Fintype.card_fin, treeSize, Nat.mul_add _ 3]
    have : 0 < 2^k := by positivity
    omega

omit hp in
theorem split_size (hk : 1 < k) :
    1 + blocks k * (treeSize (half k) + 1) ≤ treeSize k := by
  unfold treeSize
  rw [Nat.mul_add, ← Nat.mul_assoc, blocks_mul, Nat.mul_one]
  have hb := blocks_le k
  have hc : 0 < 2^k := by positivity
  have he := Nat.mul_le_mul_left (2^k) (by have := half_lt hk; omega :
    3 + 2 * half k + 2 ≤ 3 + 2*k)
  rw [Nat.mul_add _ (3 + 2 * half k) 2] at he
  omega

def node {A : Layout (half k)} (hk : 1 < k) (hv : Layout.Valid p T A)
    (C : Compiler p T n r A) :
    Compiler p T n r (Layout.split k (p ^ promotion p k) (Nat.pow_pos hp.out.pos) A) where
  code u j := Tree.scan (contribution (p ^ promotion p k) j.1) (fun i ↦
    C.code (fun s ↦ u (blockIndex k (i, s))) j.2)
  zero j z := by
    let M := p ^ promotion p k
    change Bool × A.plan.Slot at j
    obtain ⟨b,j⟩ := j
    change (Layout.split k M _ A).entry (b,j) _ = _
    rw [Layout.split_entry]
    apply sum_eq_zero
    intro i _
    change contribution M b (A.value (fun _ ↦ none) j z) = 0
    simp [C.zero, contribution]
  valid u j := by
    let M := p ^ promotion p k
    let L := Layout.split k M (Nat.pow_pos hp.out.pos) A
    change Bool × A.plan.Slot at j
    obtain ⟨b,j⟩ := j
    let sub (i : Fin (blocks k)) (s : Fin (2^half k)) := u (blockIndex k (i,s))
    let a (i) := C.code (sub i) j
    have he (i z) : (a i).val z = A.value (sub i) j z := (C.valid _ _).2.2 z
    have partial_sum (S : Finset (Fin (blocks k))) :
        Tree.Fits (ZMod p) (p^r) (2 * cap T (p^r))
          (fun z ↦ ∑ i ∈ S, contribution M b ((a i).val z)) := by
      let w (i : Fin (2^k)) := if ((blockIndex k).symm i).1 ∈ S then u i else none
      have hval : L.value w (b,j) =
          fun z ↦ ∑ i ∈ S, contribution M b ((a i).val z) := by
        funext z
        change L.entry (b,j) (fun i ↦ wire (w i) z) = _
        rw [Layout.split_entry, Layout.blockSum]
        have hs (i : Fin (blocks k)) :
            (fun s ↦ w (blockIndex k (i,s))) = if i ∈ S then sub i else fun _ ↦ none := by
          funext s
          simp [w, sub, ite_apply]
        rw [← univ_inter S, ← filter_mem_eq_inter, sum_filter]
        refine sum_congr rfl fun i _ ↦ ?_
        change contribution M b (A.value (fun s ↦ w (blockIndex k (i,s))) j z) = _
        rw [hs, he]
        split
        · rfl
        · simp [C.zero, contribution]
      rw [← hval]
      exact fits_value (Layout.valid_split hk hv) _ _
    have H := Tree.scan_spec a (Nat.le_mul_of_pos_right _ (cap_pos _ _))
      (split_compatible p (promotion p k) r b) (fun i ↦ (C.valid (sub i) j).1)
      (fun i ↦ (C.valid (sub i) j).2.1) partial_sum
    refine ⟨H.1, H.2.1.trans (by rw [Fintype.card_fin]; exact split_size hk), ?_⟩
    intro z
    refine (H.2.2 z).trans ?_
    change _ = L.entry (b,j) (fun i ↦ wire (u i) z)
    rw [Layout.split_entry, Layout.blockSum]
    exact sum_congr rfl fun i _ ↦ congrArg (contribution M b) (he i z)

def dyadic (hT : 2 ≤ T) (k : ℕ) : Compiler p T n r (Layout.dyadic p T k) := by
  rw [Layout.dyadic]
  split
  next h => exact node h.1 (Layout.valid_dyadic hT _) (dyadic hT (half k))
  next h =>
    apply leaf
    by_cases h' : 1 < k
    · omega
    · exact (Nat.pow_le_pow_right (by decide) (by omega : k ≤ 1)).trans hT
termination_by k
decreasing_by exact half_lt (by omega)

end Compiler
end SparseCounting.Expansion
