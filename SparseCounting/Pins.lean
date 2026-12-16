import SparseCounting.CubeDegree
import SparseCounting.Affinity
import SparseCounting.Average
import SparseCounting.Pattern

/-!
# Restrictions with m free variables and b fixed ones

The random part is a uniform permutation. A term survives precisely
when its support misses all the coordinates fixed to zero.
-/
noncomputable section
open Finset
namespace SparseCounting

variable {m n h : ℕ}

/-- The remaining n-m-b coordinates are zero. -/
def pin (b : ℕ) (z : Bits m) (i : Fin n) : Bool :=
  if hi : i.val < m then z ⟨i.val,hi⟩ else decide (i.val < m+b)

def restrictBits (b : ℕ) (σ : Equiv.Perm (Fin n)) (z : Bits m) : Bits n :=
  pin b z ∘ σ

theorem mem_ones (i : Fin n) (z : Bits n) : i ∈ ones z ↔ z i = true :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem ones_perm (z : Bits n) (σ : Equiv.Perm (Fin n)) :
    (ones (z ∘ σ)).card = (ones z).card := by
  unfold ones
  rw [card_filter, card_filter]
  exact Equiv.sum_comp σ (fun i ↦ if z i then 1 else 0)

theorem ones_pin {b : ℕ} (hb : m+b ≤ n) (z : Bits m) :
    (ones (n := n) (pin b z)).card = (ones z).card + b := by
  let S := ones (n := n) (pin b z)
  have h0 : (S.filter fun i ↦ i.val < m).card = (ones z).card := by
    symm
    refine card_bij (fun i _ ↦ (⟨i.val, by omega⟩ : Fin n)) ?_ ?_ ?_
    · intro i hi
      simpa [S, mem_ones, pin] using hi
    · exact fun _ _ _ _ he ↦ Fin.ext (congrArg (fun t : Fin n ↦ t.val) he)
    · intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      exact ⟨⟨i.val,he⟩, by simpa [S, mem_ones, pin, he] using hi, rfl⟩
  have h1 : (S.filter fun i ↦ ¬i.val < m).card = b := by
    rw [← card_range b]
    refine card_bij (fun i _ ↦ i.val - m) ?_ ?_ ?_
    · intro i hi
      have he := (mem_filter.mp hi).2
      simp [S, mem_ones, pin, he] at hi
      exact mem_range.mpr (by omega)
    · intro i hi j hj he
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      exact Fin.ext (by omega)
    · intro i hi
      have := mem_range.mp hi
      exact ⟨⟨m+i,by omega⟩, by simp [S, mem_ones, pin, show ¬m+i < m by omega, this], by simp⟩
  exact (card_filter_add_card_filter_not (s := S) (fun i ↦ i.val < m)).symm.trans
    (congrArg₂ Nat.add h0 h1)

theorem ones_restrict {b : ℕ} (hb : m+b ≤ n) (σ : Equiv.Perm (Fin n)) (z : Bits m) :
    (ones (restrictBits b σ z)).card = (ones z).card + b := by
  rw [restrictBits, ones_perm, ones_pin hb]

def survives (m b : ℕ) (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i ∈ S, (σ i).val < m+b

theorem survival_bound [NeZero n] (m b : ℕ) (hb : m+b ≤ n) (hh : 2*h ≤ n)
    (S : Finset (Fin n)) (hs : h ≤ S.card) :
    chance (survives m b S) ≤ 2 * (((m+b : ℕ) : ℝ) / n)^h := by
  obtain ⟨U, hU, hu⟩ := exists_subset_card_eq hs
  let z : Bits n := pin b (fun _ : Fin m ↦ true)
  have hf : freq z true = (↑(m+b : ℕ) : ℝ)/n := by
    rw [eq_div_iff (by exact_mod_cast NeZero.ne n : (n : ℝ) ≠ 0), mul_comm, freq_weight]
    change ((ones z).card : ℝ) = _
    rw [ones_pin hb]
    simp [ones]
  let y : Bits n := fun _ ↦ true
  refine le_trans ?_ ((permMass_half z y U (by omega)).trans_eq ?_)
  · apply chance_mono
    intro σ hσ i hi
    have hl := hσ i (hU hi)
    simp [z, y, pin, hl]
  · simp [y, hf, hu, div_pow]

end SparseCounting
