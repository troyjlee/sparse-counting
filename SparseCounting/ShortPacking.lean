import SparseCounting.ShortLayer

/-!
# Simultaneous address maps over the binary field

A pattern retained by both projections labels an entire row block.
Each of its holes supplies an inner bit. Each tag supplies an output bit.
-/

noncomputable section
open Finset
namespace SparseCounting.Short

structure Packing (m r c : ℕ) where
  rows : Finset (Pattern m)
  inner : Rows m r
  outer : Rows m c
  inside : ∀ s ∈ rows, Covers inner (holes s)
  outside : ∀ s ∈ rows, Covers outer (free s)

variable {m r c : ℕ}

def pack (m r c : ℕ) : Packing m r c :=
  let D := layer m (r+1)
  let E := retained D holes r
  { rows := retained E free c
    inner := greedy D holes r
    outer := greedy E free c
    inside := by
      classical
      intro s hs
      exact (mem_filter.mp (mem_filter.mp hs).1).2
    outside := by
      classical
      intro s hs
      exact (mem_filter.mp hs).2 }

theorem pack_rows (he : m = r+1+(c+1)) :
    #(layer m (r+1)) ≤ 4 * #(pack m r c).rows := by
  classical
  let D := layer m (r+1)
  let E := retained D holes r
  have hi (s) (hs : s ∈ D) : #(holes s) = r+1 := (mem_filter.mp hs).2
  have ho (s) (hs : s ∈ E) : #(free s) = c+1 := by
    rw [free, card_compl, Fintype.card_fin, hi s (mem_filter.mp hs).1]
    omega
  have h1 := retained_half D holes hi
  have h2 := retained_half E free ho
  change #D ≤ 4 * #(retained E free c)
  change #D ≤ 2 * #E at h1
  omega

def spanBits (r : ℕ) := 5*(r+1)
def sideBits (r : ℕ) := 4*r+3
def layout (r : ℕ) := pack (spanBits r) r (sideBits r)

abbrev Edge (L : Packing m r c) := ↥L.rows × Vec c
abbrev Middle (r : ℕ) := Vec r × Vec r

theorem middle_card (r : ℕ) : Fintype.card (Middle r) = 4^r := by
  rw [Fintype.card_prod,vec_card,← mul_pow]
  rfl

theorem edge_capacity (r : ℕ) :
    5^spanBits r ≤ 8*(spanBits r + 1) * Fintype.card (Edge (layout r)) := by
  have h : spanBits r = r+1+(sideBits r+1) := by unfold spanBits sideBits; omega
  have hs := pack_rows h
  have he : mass (spanBits r) (r+1) = #(layer (spanBits r) (r+1)) * (2*2^sideBits r) := by
    rw [mass,layer_card,show spanBits r - (r+1) = sideBits r + 1 by omega,
      show 4 = 2*2 from rfl, mul_pow, pow_succ]
    ring
  rw [Fintype.card_prod, Fintype.card_coe,vec_card]
  refine (peak_volume (r+1)).trans ?_
  change (spanBits r + 1) * mass (spanBits r) (r+1) ≤ _
  rw [he]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)).trans_eq ?_
  unfold layout
  ring

end SparseCounting.Short
