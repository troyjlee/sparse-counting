import SparseCounting.Sparse
import Mathlib.Tactic.Choose

/-!
# Building tables from scalar expansions

Each term carries exactly one output label. A relabeling therefore needs no
factor for the number of possible outputs.
-/

open Finset

namespace SparseCounting.Table

variable {n : ℕ} {K : Type*} [Field K]

def DegreeLE (P : Table n K) (d : ℕ) : Prop :=
  ∀ t, (P.vars t).card ≤ d

/-- Enumerate a finite family of terms in the format used for the rank bound. -/
theorem ofTerms {I : Type} [Fintype I] (label : I → Fin (n + 1)) (c : I → K)
    (v : I → Finset (Fin n)) {d : ℕ} (hv : ∀ t, (v t).card ≤ d) :
    ∃ P : Table n K, P.size = Fintype.card I ∧ P.DegreeLE d ∧
      ∀ z j, P.eval z j = ∑ i, if label i = j then c i * monomial K (v i) z else 0 := by
  let e := (Fintype.equivFin I).symm
  refine ⟨⟨Fintype.card I, label ∘ e, c ∘ e, v ∘ e⟩, rfl, fun i ↦ hv (e i), ?_⟩
  intro z j
  exact e.sum_comp (fun i ↦ if label i = j then c i * monomial K (v i) z else 0)

/-- Concatenate the expansions, even when many indices have the same label. -/
theorem pack {α : Type} [Fintype α] (label : α → Fin (n + 1)) (F : α → Bits n → K)
    {d s : ℕ} (h : ∀ a, Sparse (F a) d s) :
    ∃ P : Table n K, P.size ≤ Fintype.card α * s ∧ P.DegreeLE d ∧
      ∀ z j, P.eval z j = ∑ a, if label a = j then F a z else 0 := by
  classical
  unfold Sparse at h
  choose I fi c v hsize hdeg heval using h
  let _ : ∀ a, Fintype (I a) := fi
  obtain ⟨P, hs, hd, he⟩ := ofTerms (I := Σ a, I a) (fun t ↦ label t.1)
    (fun t ↦ c t.1 t.2) (fun t ↦ v t.1 t.2) (fun t ↦ hdeg t.1 t.2)
  refine ⟨P, ?_, hd, ?_⟩
  · rw [hs, Fintype.card_sigma]
    exact (Finset.sum_le_sum (s := univ) (fun a _ ↦ hsize a)).trans_eq (by simp)
  intro z j
  rw [he, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : label a = j <;> simp [h, heval]

/-- A positive alphabet size q requires at most q - 1 bits. Singleton
alphabets (constant guesses) really contribute zero. -/
theorem tuple_bound {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℕ) :
    Fintype.card (∀ i, Fin (q i)) ≤ 2 ^ (∑ i, (q i - 1)) := by
  rw [Fintype.card_pi, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro i _
  rw [Fintype.card_fin]
  have h : q i - 1 < 2 ^ (q i - 1) := Nat.lt_two_pow_self
  omega

/-- If the indicator for each symbol costs degree q - 1 and at most b bits
per unit of degree, any deterministic multivariate lookup adds at most one
more bit per unit. The bound counts terms across all outputs together. -/
theorem lookup {ι : Type} [Fintype ι] {q : ι → ℕ} (f : Bits n → ∀ i, Fin (q i))
    (label : (∀ i, Fin (q i)) → Fin (n + 1)) {b : ℕ}
    (h : ∀ i t, Sparse (fun z ↦ if f z i = t then (1 : K) else 0)
      (q i - 1) (2 ^ (b * (q i - 1)))) :
    ∃ P : Table n K, P.size ≤ 2 ^ ((b + 1) * (∑ i, (q i - 1))) ∧
      P.DegreeLE (∑ i, (q i - 1)) ∧
      ∀ z j, P.eval z j = if label (f z) = j then 1 else 0 := by
  classical
  let D := ∑ i, (q i - 1)
  let F (a : ∀ i, Fin (q i)) (z : Bits n) : K := if f z = a then 1 else 0
  have hf (a) : Sparse (F a) D (2 ^ (b * D)) := by
    have ht := Sparse.prod univ (fun i z ↦ if f z i = a i then (1 : K) else 0)
      (fun i ↦ q i - 1) (fun i ↦ 2 ^ (b * (q i - 1))) (fun i _ ↦ h i (a i))
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum] at ht
    refine ht.congr ?_
    intro z
    simp only [F, Finset.prod_boole, Finset.mem_univ, forall_true_left, funext_iff]
  obtain ⟨P, hs, hd, he⟩ := pack label F hf
  refine ⟨P, ?_, hd, ?_⟩
  · refine (hs.trans (Nat.mul_le_mul_right _ (tuple_bound q))).trans_eq ?_
    change 2 ^ D * 2 ^ (b * D) = 2 ^ ((b + 1) * D)
    rw [← pow_add, Nat.add_mul, Nat.one_mul, Nat.add_comm]
  intro z j
  rw [he, Finset.sum_eq_single (f z)]
  · simp [F]
  · intro a _ ha
    simp [F, Ne.symm ha]
  · simp

end SparseCounting.Table
