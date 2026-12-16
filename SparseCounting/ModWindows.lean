import SparseCounting.ModOutput
import SparseCounting.Scale

/-!
# A residue lookup with one distinguished slot

Only side slots need integer windows. On the path that always takes
the high part a residue modulo the target power of p suffices.
-/

open Finset
namespace SparseCounting

namespace Plan

theorem reduceMain_main (t : Plan) (q : ℕ) (v : t.Slot → ℕ) :
    t.reduceMain q v t.mainSlot = v t.mainSlot % q := by
  induction t with
  | leaf => rfl
  | node _ _ _ _ ih => exact ih (fun j ↦ v (false, j))

theorem reduceMain_side (t : Plan) (q : ℕ) (v : t.Slot → ℕ) (j : t.Slot)
    (hj : j ≠ t.mainSlot) : t.reduceMain q v j = v j := by
  induction t with
  | leaf => exact False.elim (hj (Subsingleton.elim (α := Unit) _ _))
  | node _ _ _ t ih =>
    obtain ⟨b, j⟩ := j
    cases b with
    | false => exact ih (fun i ↦ v (false, i)) j (fun h ↦ hj (by rw [h]; rfl))
    | true => rfl

end Plan

namespace Layout
variable {n k p T e : ℕ} [hp : Fact p.Prime]

def InSideWindows (L : Layout k) (p : ℕ) (u : Fin (2 ^ k) → Option (Fin n))
    (a r : L.plan.Slot → ℕ) (z : Bits n) : Prop :=
  ∀ j, j ≠ L.plan.mainSlot →
    a j ≤ L.value u j z ∧ L.value u j z < a j + p ^ r j

theorem decode_mod_values (T : ℕ) (hn : n ≤ 2^k) (σ : Equiv.Perm (Fin n))
    (z : Bits n) (q : ℕ) :
    let L := dyadic p T k
    L.plan.decode (L.plan.reduceMain q (fun j ↦ L.value (padding hn σ) j z)) % q =
      (weight z).val % q := by
  intro L
  let f := fun i ↦ wire (padding hn σ i) z
  exact (L.plan.decode_residue q (L.feed f)).trans (congrArg (fun x ↦ x % q)
    ((dyadic_total (p := p) T k f).trans (padding_weight hn σ z)))

/-- One table serves all target residues, including every proposed
combination of the side residues. -/
theorem mod_window_table (hT : 2 ≤ T) (hn : n ≤ 2 ^ k) (σ : Equiv.Perm (Fin n))
    (a r : (dyadic p T k).plan.Slot → ℕ)
    (hr : r (dyadic p T k).plan.mainSlot = e) :
    ∃ P : Table n (ZMod p),
      P.size ≤ 2 ^ ((Nat.log 2 T + 4101) * readCost p r) ∧
      P.DegreeLE (readCost p r) ∧
      ∀ z, (dyadic p T k).InSideWindows p (padding hn σ) a r z → P.CorrectMod (p^e) z := by
  classical
  let L := dyadic p T k
  let u := padding hn σ
  let f (z : Bits n) (j : L.plan.Slot) : Fin (p ^ r j) :=
    ⟨L.value u j z % p ^ r j, Nat.mod_lt _ (Nat.pow_pos hp.out.pos)⟩
  let v (t : ∀ j, Fin (p ^ r j)) (j : L.plan.Slot) :=
    if j = L.plan.mainSlot then (t j).val else liftWindow (a j) (p ^ r j) (t j).val
  let out (t : ∀ j, Fin (p ^ r j)) : Fin (n + 1) :=
    ⟨L.plan.decode (v t) % (p^e) % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hs (j : L.plan.Slot) (t : Fin (p ^ r j)) :
      Sparse (fun z ↦ if f z j = t then (1 : ZMod p) else 0)
        (p ^ r j - 1) (2 ^ ((Nat.log 2 T + 4100) * (p ^ r j - 1))) := by
    refine (exact_residue hT u j (r j) t.val).congr ?_
    intro z
    simp only [Fin.ext_iff, f, Nat.mod_eq_of_lt t.isLt, L]
  obtain ⟨P, hsize, hd, he⟩ := Table.lookup f out hs
  refine ⟨P, hsize, hd, ?_⟩
  intro z hz
  have hv : v (f z) = L.plan.reduceMain (p^e) (fun i ↦ L.value u i z) := by
    funext i
    by_cases hi : i = L.plan.mainSlot
    · subst i
      simp only [v, f, ite_true, Plan.reduceMain_main, L, hr]
    · rw [Plan.reduceMain_side _ _ _ i hi]
      simp only [v, ite_eq_right hi, f]
      exact liftWindow_eq (hz i hi).1 (hz i hi).2
  have hout : (out (f z)).val = (weight z).val % (p^e) := by
    change L.plan.decode (v (f z)) % (p^e) % (n+1) = _
    rw [hv, decode_mod_values (p := p) T hn σ z (p^e)]
    exact Nat.mod_eq_of_lt ((Nat.mod_le _ _).trans_lt (weight z).isLt)
  apply (Table.correctMod_iff _ _ _).mpr
  intro j
  rw [he, ← hout]
  simp only [Fin.val_inj, eq_comm (a := j)]

theorem leaf_slot (hleaf : 2^k ≤ T) :
    ∀ j : (dyadic p T k).plan.Slot, j = (dyadic p T k).plan.mainSlot := by
  rw [dyadic, dite_eq_right (show ¬(1 < k ∧ T < 2^k) by omega)]
  exact fun j ↦ Subsingleton.elim (α := Unit) j _

/-- A leaf stores the total. Its sole slot costs q - 1 and needs no window. -/
theorem leaf_mod (hT : 2 ≤ T) (hn : n ≤ 2^k) (hleaf : 2^k ≤ T) (e E : ℕ) :
    PredictsMod p T n (p^e) E (p^e - 1) := by
  classical
  let L := dyadic p T k
  let r (_ : L.plan.Slot) := e
  obtain ⟨P, hs, hd, he⟩ := mod_window_table (p := p) (e := e) hT hn 1 (fun _ ↦ 0) r rfl
  have hu : (univ : Finset L.plan.Slot) = {L.plan.mainSlot} := by
    ext j
    exact iff_of_true (mem_univ _) (mem_singleton.mpr (leaf_slot hleaf j))
  have hc : readCost p r = p^e - 1 := by
    unfold readCost
    rw [hu, sum_singleton]
  rw [hc] at hs hd
  refine ⟨Unit, inferInstance, inferInstance, fun _ ↦ P, fun _ ↦ hs, fun _ ↦ hd, ?_⟩
  intro z
  have hz := he z (fun j hj ↦ (hj (leaf_slot hleaf j)).elim)
  simp [failures, hz]

end Layout
end SparseCounting
