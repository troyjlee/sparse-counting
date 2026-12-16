import SparseCounting.Collected
import SparseCounting.Compose

/-!
# Explicit term emission and branch composition

The enumeration order of a finite loop is immaterial. The indices run
over the dictionaries' actual supports. No loop ranges over the powerset
of the input positions.
-/
noncomputable section
open Finset
namespace SparseCounting.Expansion

variable {n m : ℕ} {K : Type} [Field K]

def emit {I : Type} [Fintype I] (label : I → Fin (n+1)) (c : I → K)
    (v : I → Finset (Fin n)) : Table n K :=
  let e := (Fintype.equivFin I).symm
  ⟨Fintype.card I, label ∘ e, c ∘ e, v ∘ e⟩

theorem emit_eval {I : Type} [Fintype I] (label : I → Fin (n+1)) (c : I → K)
    (v : I → Finset (Fin n)) (z : Bits n) (j : Fin (n+1)) :
    (emit label c v).eval z j = ∑ i, if label i = j then c i * monomial K (v i) z else 0 :=
  (Fintype.equivFin I).symm.sum_comp (fun i ↦
    if label i = j then c i * monomial K (v i) z else 0)

omit [Field K] in
theorem emit_deg {I : Type} [Fintype I] (label : I → Fin (n+1)) (c : I → K)
    (v : I → Finset (Fin n)) {d : ℕ} (h : ∀ a, (v a).card ≤ d) :
    (emit label c v).DegreeLE d := fun t ↦ h ((Fintype.equivFin I).symm t)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}

omit [Fintype ι] in
theorem monomial_many (u : ι → Finset (Fin n)) (S : Finset ι) (z : Bits n) :
    monomial K (S.biUnion u) z = ∏ i ∈ S, monomial K (u i) z := by
  induction S using Finset.induction_on with
  | empty => simp [monomial]
  | insert i S hi ih => rw [biUnion_insert, Sparse.monomial_union, ih, prod_insert hi]

abbrev Choices (P : ∀ i, Fin (q i) → Poly n K) (a : ∀ i, Fin (q i)) :=
  ∀ i, ↥(P i (a i)).support

/-- Iterate over residue tuples, then the Cartesian product of their keys. -/
def output (P : ∀ i, Fin (q i) → Poly n K) (label : (∀ i, Fin (q i)) → Fin (n+1)) :
    Table n K :=
  emit (I := Σ a, Choices P a) (fun a ↦ label a.1)
    (fun a ↦ ∏ i, P i (a.1 i) (a.2 i)) (fun a ↦ univ.biUnion (fun i ↦ (a.2 i).val))

theorem choice_eval (P : ∀ i, Fin (q i) → Poly n K) (a : ∀ i, Fin (q i)) (z : Bits n) :
    (∑ v : Choices P a, (∏ i, P i (a i) (v i)) *
      monomial K (univ.biUnion (fun i ↦ (v i).val)) z) =
    ∏ i, eval z (P i (a i)) := by
  have h (i) : eval z (P i (a i)) = ∑ v : ↥(P i (a i)).support,
      P i (a i) v * monomial K v.val z := by
    rw [eval_sum]
    exact (sum_coe_sort _ _).symm
  simp_rw [h]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun v _ ↦ by rw [monomial_many, prod_mul_distrib]

theorem output_eval (P : ∀ i, Fin (q i) → Poly n K) (label : (∀ i, Fin (q i)) → Fin (n+1))
    (z : Bits n) (f : ∀ i, Fin (q i))
    (h : ∀ i t, eval z (P i t) = if f i = t then 1 else 0) (j : Fin (n+1)) :
    (output P label).eval z j = if j = label f then 1 else 0 := by
  rw [output, emit_eval, Fintype.sum_sigma]
  have he (a : ∀ i, Fin (q i)) : (∏ i, eval z (P i (a i))) =
      if f = a then 1 else 0 := by
    simp only [h, prod_boole, mem_univ, forall_true_left, funext_iff]
  rw [sum_eq_single f]
  · by_cases hl : label f = j
    · simp only [hl, ↓reduceIte, choice_eval, he]
    · simp [hl, Ne.symm hl]
  · intro a _ ha
    by_cases hl : label a = j
    · simp only [hl, ↓reduceIte, choice_eval, he, Ne.symm ha]
    · simp [hl]
  · simp

theorem output_bound (P : ∀ i, Fin (q i) → Poly n K) (label : (∀ i, Fin (q i)) → Fin (n+1))
    {b : ℕ} (h : ∀ i t, (P i t).support.card ≤ 2^(b*(q i-1)) ∧
      ∀ a ∈ (P i t).support, a.card ≤ q i-1) :
    let D := ∑ i, (q i-1)
    (output P label).size ≤ 2^((b+1)*D) ∧ (output P label).DegreeLE D := by
  intro D
  constructor
  · change Fintype.card (Σ a, Choices P a) ≤ _
    rw [Fintype.card_sigma]
    have hc (a) : Fintype.card (Choices P a) ≤ 2^(b*D) := by
      unfold Choices D
      rw [Fintype.card_pi, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      exact prod_le_prod fun i _ ↦ (Fintype.card_coe _).le.trans (h _ _).1
    refine (sum_le_sum (s := univ) (fun a _ ↦ hc a)).trans ?_
    rw [sum_const, card_univ, smul_eq_mul]
    refine (Nat.mul_le_mul_right _ (Table.tuple_bound q)).trans_eq ?_
    rw [← pow_add, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  · apply emit_deg
    intro a
    exact card_biUnion_le.trans (sum_le_sum (fun i _ ↦ (h _ _).2 _ (a.2 i).property))

/-- Copy the sample table once. Each term selects exactly one branch. -/
def compose (P : Table m K) (x : Fin m → Fin n) (Q : Fin (m+1) → Table n K) : Table n K :=
  emit (I := Σ i : Fin P.size, Fin (Q (P.label i)).size)
    (fun a ↦ (Q (P.label a.1)).label a.2)
    (fun a ↦ P.coeff a.1 * (Q (P.label a.1)).coeff a.2)
    (fun a ↦ (P.vars a.1).image x ∪ (Q (P.label a.1)).vars a.2)

theorem compose_spec (P : Table m K) (x : Fin m → Fin n) (Q : Fin (m+1) → Table n K)
    {d e s : ℕ} (hP : P.DegreeLE d) (hs : ∀ i, (Q i).size ≤ s)
    (hQ : ∀ i, (Q i).DegreeLE e) :
    (compose P x Q).size ≤ P.size * s ∧ (compose P x Q).DegreeLE (d+e) ∧
    ∀ z, P.Correct (z ∘ x) → ∀ j, (compose P x Q).eval z j =
      (Q (weight (z ∘ x))).eval z j := by
  refine ⟨?_, ?_, ?_⟩
  · change Fintype.card (Σ i : Fin P.size, Fin (Q (P.label i)).size) ≤ _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (sum_le_sum (s := univ) (fun i _ ↦ hs (P.label i))).trans_eq (by simp)
  · apply emit_deg
    intro a
    exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (hP a.1))
      (hQ (P.label a.1) a.2))
  intro z hz j
  have hr := P.read_correct (fun i ↦ (Q i).eval z j) hz
  rw [Table.read_eq_sum] at hr
  rw [compose, emit_eval, Fintype.sum_sigma]
  refine Eq.trans ?_ hr
  apply sum_congr rfl
  intro i _
  rw [Table.eval, Finset.sum_mul]
  apply sum_congr rfl
  intro u _
  simp only [Sparse.monomial_union, monomial_image, ite_mul, zero_mul]
  split
  · unfold Table.term monomial
    ac_rfl
  · rfl

end SparseCounting.Expansion
