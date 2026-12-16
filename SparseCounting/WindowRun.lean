import SparseCounting.SlotCompiler
import SparseCounting.Emit
import Mathlib.Order.Interval.Finset.Nat

/-!
# Computing a whole window table

Every slot uses a single register for all its residues. The outer loop
visits every residue tuple, even a tuple whose term product is empty.
For each tuple check for empty factors first, then enumerate only products
that actually emit a term.
-/
noncomputable section
open Finset
namespace SparseCounting.Expansion

variable {n p T k r D : ℕ} [hp : Fact p.Prime]

def width (T D : ℕ) := 2 ^ ((Nat.log 2 T + 4101) * D)

def gateBudget (w : ℕ) := joinCost w (w * (2*w)) (w * (2*w))

omit hp in
theorem width_pos (T D : ℕ) : 0 < width T D := by unfold width; positivity

omit hp in
theorem width_mono {d : ℕ} (h : d ≤ D) : width T d ≤ width T D :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)

omit hp in
theorem width_ge (T D : ℕ) : 2^D ≤ width T D :=
  Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega))

omit hp in
theorem width_slot {q : ℕ} (h : q-1 ≤ D) :
    q ≤ width T D ∧ cap T q ≤ width T D := by
  have hx : q-1 < 2^(q-1) := Nat.lt_two_pow_self
  exact ⟨(show q ≤ 2^(q-1) by omega).trans
    ((Nat.pow_le_pow_right (by decide) h).trans (width_ge T D)),
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by omega) h)⟩

def slot (hT : 2 ≤ T) (u : Fin (2^k) → Option (Fin n))
    (j : (Layout.dyadic p T k).plan.Slot) (r : ℕ) : Register n (p^r) (ZMod p) × ℕ :=
  ((Compiler.dyadic (p := p) (r := r) hT k).code u j).run (p^r) (ZMod p)

theorem slot_spec (hT : 2 ≤ T) (u : Fin (2^k) → Option (Fin n))
    (j : (Layout.dyadic p T k).plan.Slot) (h : p^r-1 ≤ D) :
    let R := slot hT u j r
    Represents R.1 ((Layout.dyadic p T k).value u j) ∧
    (∀ t, (R.1 t).support.card ≤ cap T (p^r) ∧ ∀ a ∈ (R.1 t).support, a.card ≤ p^r-1) ∧
    R.2 ≤ treeSize k * gateBudget (width T D) := by
  intro R
  let C := Compiler.dyadic (p := p) (n := n) (r := r) hT k
  obtain ⟨hs,hn,he⟩ := C.valid u j
  obtain ⟨hr,_,hc⟩ := Tree.run_spec (Nat.pow_pos hp.out.pos) _ hs
  have he' : Represents R.1 ((Layout.dyadic p T k).value u j) := by
    rw [← funext he]
    exact hr
  refine ⟨he', ?_, ?_⟩
  · intro t
    apply collected
    refine (Layout.exact_residue hT u j r t.val).congr ?_
    intro z
    rw [he' z t]
    simp only [delta, Nat.mod_eq_of_lt t.isLt]
  · obtain ⟨hq,hc'⟩ := width_slot (T := T) h
    refine hc.trans ?_
    unfold gateBudget joinCost
    gcongr

/-- Scan the entire interval. Only one index can have the requested residue. -/
def lift (a q b : ℕ) : ℕ :=
  ∑ i ∈ Ico a (a+q), if i % q = b then i else 0

omit hp in
theorem lift_spec {a q x : ℕ} (hl : a ≤ x) (hu : x < a+q) :
    lift a q (x%q) = x := by
  rw [lift, sum_eq_single_of_mem x (mem_Ico.mpr ⟨hl,hu⟩), ite_eq_left rfl]
  intro i hi hne
  obtain ⟨ha,hb⟩ := mem_Ico.mp hi
  exact ite_eq_right (fun h ↦ hne (interval_unique ha hb hl hu h))

def decode (n p : ℕ) (t : Plan) (a r : t.Slot → ℕ) (v : ∀ i, Fin (p^r i)) : Fin (n+1) :=
  ⟨t.decode (fun i ↦ lift (a i) (p^r i) (v i).val) % (n+1), Nat.mod_lt _ (by omega)⟩

/-- Term and index operations for the loop overhead and output enumeration.
The tree-size factor allows a fresh evaluation for each synthetic center. -/
def emitCost (k slots letters tuples terms : ℕ) :=
  (treeSize k + 1) * (slots+1) * (letters+1) * (tuples+terms+1)

open scoped Classical in
def window (hT : 2 ≤ T) (hn : n ≤ 2^k) (σ : Equiv.Perm (Fin n))
    (a r : (Layout.dyadic p T k).plan.Slot → ℕ) : Table n (ZMod p) × ℕ :=
  let L := Layout.dyadic p T k
  let R := fun j ↦ slot hT (padding hn σ) j (r j)
  let P := output (fun j ↦ (R j).1) (decode n p L.plan a r)
  let cost := emitCost k (Fintype.card L.plan.Slot) (∑ j, p^r j)
    (Fintype.card (∀ j, Fin (p^r j))) P.size
  (P, (∑ j, (R j).2) + cost)

def windowBudget (k w : ℕ) :=
  let s := 2*k + 1
  s * (treeSize k * gateBudget w) + emitCost k s (s*w) w w

theorem window_spec (hT : 2 ≤ T) (hn : n ≤ 2^k) (σ : Equiv.Perm (Fin n))
    (a r : (Layout.dyadic p T k).plan.Slot → ℕ) (hd : Layout.readCost p r ≤ D) :
    let R := window hT hn σ a r
    R.1.size ≤ width T D ∧ R.1.DegreeLE D ∧ R.2 ≤ windowBudget k (width T D) ∧
    ∀ z, (Layout.dyadic p T k).InWindows p (padding hn σ) a r z → R.1.Correct z := by
  classical
  intro R
  let L := Layout.dyadic p T k
  let u := padding hn σ
  let q := fun j ↦ p^r j
  let W := width T D
  let v := fun j ↦ slot hT u j (r j)
  let P := fun j ↦ (v j).1
  let label := decode n p L.plan a r
  have h (j) : p^r j - 1 ≤ D :=
    (single_le_sum (f := fun j ↦ p^r j - 1) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans hd
  have hr (j) := slot_spec hT u j (h j)
  obtain ⟨hs,hdeg⟩ := output_bound P label (b := Nat.log 2 T + 4100)
    (fun j ↦ (hr j).2.1)
  have hsize : R.1.size ≤ W := hs.trans (width_mono hd)
  refine ⟨hsize, fun i ↦ (hdeg i).trans hd, ?_, ?_⟩
  · have hj : Fintype.card L.plan.Slot ≤ 2*k+1 :=
      (Layout.width_bound T k).trans (by omega)
    have hq : ∑ j, q j ≤ (2*k+1)*W :=
      (sum_le_sum (s := univ) (fun i _ ↦ (width_slot (T := T) (h i)).1)).trans
        (by rw [sum_const, card_univ, smul_eq_mul]; exact Nat.mul_le_mul_right _ hj)
    have ht : Fintype.card (∀ j, Fin (q j)) ≤ W := (Table.tuple_bound q).trans
      ((Nat.pow_le_pow_right (by decide) hd).trans (width_ge T D))
    apply Nat.add_le_add
    · refine (sum_le_sum (s := univ) (fun i _ ↦ (hr i).2.2)).trans ?_
      rw [sum_const, card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hj
    · change emitCost k (Fintype.card L.plan.Slot) (∑ j, q j)
        (Fintype.card (∀ j, Fin (q j))) R.1.size ≤ emitCost k _ _ W W
      unfold emitCost
      gcongr
  · intro z hz j
    let f := fun i ↦ (⟨L.value u i z % q i, Nat.mod_lt _ (Nat.pow_pos hp.out.pos)⟩ : Fin (q i))
    have he (i t) : eval z (P i t) = if f i = t then 1 else 0 := by
      refine ((hr i).1 z t).trans ?_
      simp only [delta, f, Fin.ext_iff, L, q]
    have hl : label f = weight z := by
      apply Fin.ext
      have ht (i) : lift (a i) (q i) (f i).val = L.value u i z :=
        lift_spec (hz i).1 (hz i).2
      change L.plan.decode (fun i ↦ lift (a i) (q i) (f i).val) % (n+1) = _
      rw [funext ht]
      have hval := (Layout.decode_values (p := p) T u z).trans (padding_weight hn σ z)
      exact (congrArg (fun x ↦ x % (n+1)) hval).trans (Nat.mod_eq_of_lt (weight z).isLt)
    exact (output_eval P label z f he j).trans (by rw [hl])

end SparseCounting.Expansion
