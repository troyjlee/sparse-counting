import SparseCounting.CountingProgram

/-!
# The work and failure recurrences

The multiplication of table sizes adds their exponents. The inner call
uses at most half of the available exponent. This leaves room to sum
the work of all the outer branches and to sample their shared coins.
-/

noncomputable section
open Finset
namespace SparseCounting.Expansion

variable {n p T A : ℕ} [hp : Fact p.Prime]

omit hp in
theorem window_mono {k a b : ℕ} (h : a ≤ b) :
    windowBudget k a ≤ windowBudget k b := by
  unfold windowBudget gateBudget joinCost emitCost
  dsimp
  gcongr

theorem step_good (hT : 128 ≤ T) (hn : T < n) (ha : 1 ≤ A)
    (B : Program p (n/64)) (hB : Good B T (A+1)) :
    Good (step hT hn A B) T A := by
  let k := Nat.clog 2 n
  let d := degree p T (n/64) (A+1)
  let e := localDegree p * Nat.sqrt (n*A)
  let D := degree p T n A
  let w := width T D
  have hde : d+e ≤ D := (step_degrees p T n ha).1
  have hd : 2*d ≤ D := (step_degrees p T n ha).2
  have hw : width T d * width T e ≤ w := (width_add T d e).le.trans (width_mono hde)
  have hw' : width T d ^ 2 ≤ w := by
    rw [sq, width_add, ← two_mul]
    exact width_mono hd
  obtain ⟨h4,h1,h2⟩ := width_space (p := p) hT (by omega : 0 < n) ha
  let R := branch p T hT A (n := n)
  have hr (i : Draw n) (j : B.Ω) :=
    compose_spec (B.run j).1 i.1.2 (fun t ↦ (R i t).1) (hB.1 j).2.1
      (fun t ↦ (branch_spec (p := p) hT hn ha i t).1)
      (fun t ↦ (branch_spec (p := p) hT hn ha i t).2.1)
  constructor
  · rintro ⟨i,j⟩
    obtain ⟨hs,hdeg,_⟩ := hr i j
    have hsize := hs.trans ((Nat.mul_le_mul_right _ (hB.1 j).1).trans hw)
    refine ⟨hsize, fun a ↦ (hdeg a).trans hde, ?_⟩
    let P := compose (B.run j).1 i.1.2 (fun t ↦ (R i t).1)
    let fees := ∑ t, (R i t).2
    have hi : B.coins.charge + (B.run j).2 ≤ w^16 := by
      refine (hB.1 j).2.2.trans ?_
      change width T d ^ 32 ≤ _
      rw [show 32 = 2*16 from rfl, pow_mul]
      exact Nat.pow_le_pow_left hw' _
    have hu : (B.run j).1.size ≤ w := (hB.1 j).1.trans
      (width_mono ((Nat.le_add_right d e).trans hde))
    have ht (t : Fin (n/64+1)) : (R i t).2 ≤ w^24 :=
      (branch_spec (p := p) hT hn ha i t).2.2.1.trans
        ((window_mono (width_mono ((Nat.le_add_left e d).trans hde))).trans
          (window_budget h4 h2))
    have hf : fees ≤ (n+1)*w^24 := by
      refine (sum_le_sum (s := univ) (fun t _ ↦ ht t)).trans ?_
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    let bigger : 128 ≤ n := by omega
    change (outer bigger).charge + B.coins.charge +
      ((B.run j).2 + fees + mergeCost n (B.run j).1.size P.size) ≤ w^32
    have hg := frame_budget h4 h1 hu hsize hi hf
    calc
      _ = (outer bigger).charge + (B.coins.charge + (B.run j).2) + fees +
          mergeCost n (B.run j).1.size P.size := by ring
      _ ≤ _ := le_trans (by gcongr; exact outer_bound bigger) hg
  · intro z
    let _ : NeZero n := ⟨by omega⟩
    let _ : NeZero (n/64) := ⟨by omega⟩
    let L := Layout.dyadic p T k
    let hpad : n ≤ 2^k := Nat.le_pow_clog (by decide) n
    let a (i : Draw n) := start L hpad (A+1) i.2 (weight (z ∘ i.1.2))
    let bad (i : Draw n) := ¬ L.InWindows p (padding hpad i.1.1) (a i)
      (digits p L.plan k (A+1)) z
    let miss (i : Draw n) (j : B.Ω) := ¬ (B.run j).1.Correct (z ∘ i.1.2)
    refine failures_pair (Ω := Draw n) (Δ := B.Ω) _ bad miss ?_
      (cover_draw (p := p) hT hn ha z) ?_
    · intro i j hij
      refine or_iff_not_imp_left.mpr fun hi hj ↦ hij ?_
      intro v
      have hb := (branch_spec (p := p) hT hn ha i (weight (z ∘ i.1.2))).2.2.2 z (not_not.mp hi)
      exact ((hr i j).2.2 z hj v).trans (hb v)
    · intro i
      rw [← pow_succ']
      exact hB.2 _

/-- This definition is uniform in n and A. The real-valued scale
constant used in the proof does not occur in the program. -/
def build (p : ℕ) [Fact p.Prime] (hT : 128 ≤ T) (n A : ℕ) : Program p n :=
  if h : n ≤ T ∨ n ≤ A then base p n
  else step hT (by omega : T < n) A (build p hT (n/64) (A+1))
termination_by n
decreasing_by omega

theorem build_good (hT : 128 ≤ T) (hn : 0 < n) (ha : 1 ≤ A) :
    Good (build p hT n A) T A := by
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    rw [build]
    split
    next h => exact base_good hT hn ha h
    next h => exact step_good hT (by omega) ha _ (ih (n/64) (by omega) (by omega) (by omega))

end SparseCounting.Expansion
