import SparseCounting.Pack
import SparseCounting.Residue

/-!
# One lookup branch for a proposed sample count

The modulus at a slot can be 1. This covers an interval containing only one
integer without charging for that slot. The branch is a bounded table on every
input, and it computes the true count whenever all the windows are correct.
-/

open Finset

namespace SparseCounting

/-- Permute the real inputs and keep the last N - n positions zero. -/
def padding {n N : ℕ} (hn : n ≤ N) (σ : Equiv.Perm (Fin n)) : Fin N → Option (Fin n) :=
  let e : Fin n ⊕ Fin (N - n) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  Sum.elim (some ∘ σ) (fun _ ↦ none) ∘ e.symm

theorem padding_weight {n N : ℕ} (hn : n ≤ N) (σ : Equiv.Perm (Fin n)) (z : Bits n) :
    ∑ i, wire (padding hn σ i) z = (weight z).val := by
  let e : Fin n ⊕ Fin (N - n) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  rw [← e.sum_comp (fun i ↦ wire (padding hn σ i) z), Fintype.sum_sum_type]
  change (∑ i, wire (Sum.elim (some ∘ σ) (fun _ ↦ none) (e.symm (e (Sum.inl i)))) z) +
    (∑ j, wire (Sum.elim (some ∘ σ) (fun _ ↦ none) (e.symm (e (Sum.inr j)))) z) = _
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    wire, Finset.sum_const_zero, add_zero]
  rw [Equiv.sum_comp σ (fun i ↦ if z i then (1 : ℕ) else 0)]
  simp [Finset.sum_boole, weight]

open scoped Classical in
/-- Choose the unique integer matching the interval and residue, with an
arbitrary fixed fallback for inconsistent inputs. -/
noncomputable def liftWindow (a q b : ℕ) : ℕ :=
  if h : ∃ x, a ≤ x ∧ x < a + q ∧ x % q = b then h.choose else a

theorem liftWindow_eq {a q x : ℕ} (ha : a ≤ x) (hx : x < a + q) :
    liftWindow a q (x % q) = x := by
  have h : ∃ y, a ≤ y ∧ y < a + q ∧ y % q = x % q := ⟨x, ha, hx, rfl⟩
  rw [liftWindow, dite_eq_left h]
  exact interval_unique h.choose_spec.1 h.choose_spec.2.1 ha hx h.choose_spec.2.2

namespace Layout

variable {n p k T : ℕ} [hp : Fact p.Prime]

/-- The sum of q - 1, rather than q, lets us count constant guesses for free. -/
def readCost {ι : Type} [Fintype ι] (p : ℕ) (r : ι → ℕ) : ℕ :=
  ∑ j, (p ^ r j - 1)

def InWindows (A : Layout k) (p : ℕ) (u : Fin (2 ^ k) → Option (Fin n))
    (a r : A.plan.Slot → ℕ) (z : Bits n) : Prop :=
  ∀ j, a j ≤ A.value u j z ∧ A.value u j z < a j + p ^ r j

/-- One table, with total size bounded over all output labels simultaneously.
The proposed windows and permutation are fixed before seeing z. -/
theorem window_table (hT : 2 ≤ T) (hn : n ≤ 2 ^ k) (σ : Equiv.Perm (Fin n))
    (a r : (dyadic p T k).plan.Slot → ℕ) :
    ∃ P : Table n (ZMod p),
      P.size ≤ 2 ^ ((Nat.log 2 T + 4101) * readCost p r) ∧
      P.DegreeLE (readCost p r) ∧
      ∀ z, (dyadic p T k).InWindows p (padding hn σ) a r z → P.Correct z := by
  let A := dyadic p T k
  let u := padding hn σ
  let f (z : Bits n) (j : A.plan.Slot) : Fin (p ^ r j) :=
    ⟨A.value u j z % p ^ r j, Nat.mod_lt _ (Nat.pow_pos hp.out.pos)⟩
  let out (t : ∀ j, Fin (p ^ r j)) : Fin (n + 1) :=
    ⟨A.plan.decode (fun j ↦ liftWindow (a j) (p ^ r j) (t j).val) % (n + 1),
      Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hs (j : A.plan.Slot) (t : Fin (p ^ r j)) :
      Sparse (fun z ↦ if f z j = t then (1 : ZMod p) else 0)
        (p ^ r j - 1) (2 ^ ((Nat.log 2 T + 4100) * (p ^ r j - 1))) := by
    refine (exact_residue hT u j (r j) t.val).congr ?_
    intro z
    simp only [Fin.ext_iff, f, Nat.mod_eq_of_lt t.isLt, A]
  obtain ⟨P, hsize, hd, he⟩ := Table.lookup f out hs
  refine ⟨P, hsize, hd, ?_⟩
  intro z hz j
  have hval (i : A.plan.Slot) :
      liftWindow (a i) (p ^ r i) (f z i).val = A.value u i z :=
    liftWindow_eq (hz i).1 (hz i).2
  have hout : out (f z) = weight z := by
    apply Fin.ext
    change A.plan.decode (fun i ↦ liftWindow (a i) (p ^ r i) (f z i).val) % (n + 1) = _
    rw [funext hval]
    have h := (decode_values (p := p) T u z).trans (padding_weight hn σ z)
    exact (congrArg (fun x ↦ x % (n + 1)) h).trans (Nat.mod_eq_of_lt (weight z).isLt)
  simp only [he, hout, eq_comm (a := weight z)]

end Layout
end SparseCounting
