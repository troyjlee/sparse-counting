import SparseCounting.ExpansionBudget
import SparseCounting.SyntheticCenters
import SparseCounting.Rejection

/-!
# The joint expansion algorithm

The sampling program describes independent rolls, with an explicit
permutation and position tuples. For a fixed outcome the deterministic
code produces a table and its work charge.
-/

noncomputable section
open Finset
namespace SparseCounting.Expansion

structure Program (p n : ℕ) where
  Ω : Type
  [finite : Fintype Ω]
  [inhabited : Nonempty Ω]
  coins : Source Ω
  run : Ω → Table n (ZMod p) × ℕ

attribute [instance] Program.finite Program.inhabited

variable {n p A T : ℕ} [hp : Fact p.Prime]

def Good (B : Program p n) (T A : ℕ) : Prop :=
  let d := degree p T n A
  let w := width T d
  (∀ ω, (B.run ω).1.size ≤ w ∧ (B.run ω).1.DegreeLE d ∧
    B.coins.charge + (B.run ω).2 ≤ w^32) ∧
  ∀ z, 2^A * failures (fun ω ↦ ¬ (B.run ω).1.Correct z) ≤ Fintype.card B.Ω

def exactTable (p n : ℕ) [Fact p.Prime] : Table n (ZMod p) :=
  output (q := fun _ : Fin n ↦ 2) (fun i ↦ load (some i))
    (fun a ↦ weight (fun i ↦ decide (a i = 1)))

theorem exactTable_spec (p n : ℕ) [Fact p.Prime] :
    (exactTable p n).size ≤ 2^(2*n) ∧ (exactTable p n).DegreeLE n ∧
    ∀ z, (exactTable p n).Correct z := by
  let P (i : Fin n) := (load (some i) : Register n 2 (ZMod p))
  let out (a : Fin n → Fin 2) := weight (fun i ↦ decide (a i = 1))
  have hv (i t) : (P i t).support ⊆ ({∅, {i}} : Finset (Finset (Fin n))) := by
    refine Finsupp.support_add.trans ?_
    rw [← singleton_union]
    exact union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset
  obtain ⟨hs,hd⟩ := output_bound (b := 1) P out (by
    intro i t
    refine ⟨(card_le_card (hv i t)).trans ?_, ?_⟩
    · simp
    · intro a ha
      have h := hv i t ha
      simp at h
      rcases h with rfl|rfl <;> simp)
  have he : (∑ _ : Fin n, (2-1 : ℕ)) = n := by simp
  rw [he] at hs hd
  refine ⟨hs,hd,?_⟩
  intro z j
  let f (i) : Fin 2 := if z i then 1 else 0
  have h (i t) : eval z (P i t) = if f i = t then 1 else 0 := by
    refine (load_spec (K := ZMod p) (some i) z t).trans ?_
    cases h : z i <;> simp [f, wire, delta, h, Fin.ext_iff]
  have hout : out f = weight z := by
    apply congrArg weight
    funext i
    cases h : z i <;> simp [f,h]
  exact (output_eval P out z f h j).trans (by rw [hout])

def base (p n : ℕ) [Fact p.Prime] : Program p n where
  Ω := Unit
  coins := Source.unit
  run _ :=
    let P := exactTable p n
    (P, mergeCost n (2^n) P.size)

theorem base_good (hT : 128 ≤ T) (hn : 0 < n) (ha : 1 ≤ A) (h : n ≤ T ∨ n ≤ A) :
    Good (base p n) T A := by
  let d := degree p T n A
  let w := width T d
  have hn' := base_degree (p := p) hT hn ha h
  have hsize : 2^(2*n) ≤ w := by
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul (by omega) hn'
  obtain ⟨hs,hd,he⟩ := exactTable_spec p n
  obtain ⟨hw,h1,_⟩ := width_space (p := p) hT hn ha
  constructor
  · intro ω
    refine ⟨hs.trans hsize, fun i ↦ (hd i).trans hn', ?_⟩
    have h2 : 2^n ≤ w := (Nat.pow_le_pow_right (by decide) (by omega : n ≤ 2*n)).trans hsize
    have hf := frame_budget hw h1 h2 (hs.trans hsize) (Nat.zero_le _) (Nat.zero_le _)
    change 0 + mergeCost n (2^n) (exactTable p n).size ≤ _
    exact le_trans (Nat.add_le_add_right (Nat.zero_le _) _) hf
  · intro z
    change 2^A * failures (fun _ : Unit ↦ ¬ (exactTable p n).Correct z) ≤ _
    simp [failures,he]

def outer (h : 128 ≤ n) : Source (Draw n) :=
  .pair (.pair (Source.permutation n) (Source.tuple n (by omega) (n/64)))
    (Source.tuple (n/64) (by omega) n)

omit hp in
theorem outer_bound (h : 128 ≤ n) : (outer h).charge ≤ frameCost n := by
  rw [outer, Source.charge, Source.charge, frameCost]
  have h1 := Source.permutation_charge n
  have h2 := Source.tuple_charge (by omega : 0 < n) le_rfl (by omega : n/64 ≤ n)
  have h3 := Source.tuple_charge (by omega : 0 < n/64) (by omega : n/64 ≤ n) le_rfl
  have h4 := Nat.mul_le_mul_right (3*n+2) (by omega : n/64 ≤ n)
  omega

def branch (p T : ℕ) [Fact p.Prime] (ht : 128 ≤ T) (A : ℕ)
    (i : Draw n) (t : Fin (n/64+1)) : Table n (ZMod p) × ℕ :=
  let k := Nat.clog 2 n
  let L := Layout.dyadic p T k
  let hn := Nat.le_pow_clog (by decide : 1 < 2) n
  window (by omega : 2 ≤ T) hn i.1.1 (start L hn (A+1) i.2 t) (digits p L.plan k (A+1))

/-- The recursive call is shared across every proposed sample count. -/
def step (ht : 128 ≤ T) (hn : T < n) (A : ℕ) (B : Program p (n/64)) :
    Program p n :=
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero (n/64) := ⟨by omega⟩
  { Ω := Draw n × B.Ω
    coins := .pair (outer (by omega)) B.coins
    run := fun ω ↦
      let inner := B.run ω.2
      let R := branch p T ht A ω.1
      let P := compose inner.1 ω.1.1.2 (fun t ↦ (R t).1)
      (P, inner.2 + (∑ t, (R t).2) + mergeCost n inner.1.size P.size) }

omit hp in
theorem bump_sqrt (hn : 0 < n) (ha : 1 ≤ A) :
    Nat.sqrt (n*(A+1)) ≤ 2 * Nat.sqrt (n*A) := by
  have hx := Nat.sqrt_pos.mpr (Nat.mul_pos hn ha)
  have h1 := Nat.lt_succ_sqrt' (n*A)
  have h2 := Nat.sqrt_le' (n*(A+1))
  have h3 := Nat.le_mul_of_pos_right n ha
  by_contra! h
  have h4 := Nat.pow_le_pow_left (show 2*Nat.sqrt (n*A)+1 ≤ _ from h) 2
  nlinarith

theorem branch_spec (ht : 128 ≤ T) (hn : T < n) (ha : 1 ≤ A)
    (i : Draw n) (t : Fin (n/64+1)) :
    let k := Nat.clog 2 n
    let hn' : n ≤ 2^k := Nat.le_pow_clog (by decide) _
    let L := Layout.dyadic p T k
    let a := start L hn' (A+1) i.2 t
    let r := digits p L.plan k (A+1)
    let d := localDegree p * Nat.sqrt (n*A)
    let R := branch p T ht A i t
    R.1.size ≤ width T d ∧ R.1.DegreeLE d ∧ R.2 ≤ windowBudget k (width T d) ∧
    ∀ z, L.InWindows p (padding hn' i.1.1) a r z → R.1.Correct z := by
  intro k hpad L a r d R
  refine window_spec (by omega : 2 ≤ T) hpad i.1.1 a r ?_
  refine (digits_total (p := p) (by omega : 1 ≤ T) (by omega : 128 ≤ n)
    (by omega : 1 ≤ A+1)).trans ?_
  exact (Nat.mul_le_mul_left _ (bump_sqrt (by omega : 0 < n) ha)).trans_eq
    (by unfold d localDegree; ring)

end SparseCounting.Expansion
