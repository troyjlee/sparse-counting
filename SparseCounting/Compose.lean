import SparseCounting.Windows

/-!
# Composing a sample predictor and a family of lookup branches

The sample map need not be injective. Every monomial of the sample table
is multiplied only by terms of the branch indicated by its label.
-/

open Finset

namespace SparseCounting

variable {m n : ℕ} {K : Type*} [Field K]

/-- Identification of variables is exact on bits, even for repeated samples. -/
theorem monomial_image (x : Fin m → Fin n) (s : Finset (Fin m)) (z : Bits n) :
    monomial K (s.image x) z = monomial K s (z ∘ x) := by
  induction s using Finset.induction_on with
  | empty => simp [monomial]
  | @insert i s _ ih =>
    rw [image_insert, ← singleton_union, Sparse.monomial_union, ← singleton_union,
      Sparse.monomial_union, ih]
    simp [monomial]

namespace Table

/-- The number of branches does not enter either bound. When the sample
indicators are correct, this computes the vector from just the true branch. -/
theorem compose (P : Table m K) (x : Fin m → Fin n) (Q : Fin (m + 1) → Table n K)
    {d e s : ℕ} (hP : P.DegreeLE d) (hs : ∀ i, (Q i).size ≤ s)
    (hQ : ∀ i, (Q i).DegreeLE e) :
    ∃ R : Table n K, R.size ≤ P.size * s ∧ R.DegreeLE (d + e) ∧
      ∀ z, P.Correct (z ∘ x) → ∀ j, R.eval z j = (Q (weight (z ∘ x))).eval z j := by
  let B (t : Fin P.size) := Q (P.label t)
  let I := Σ t : Fin P.size, Fin (B t).size
  let v (a : I) := (P.vars a.1).image x ∪ (B a.1).vars a.2
  have hv (a : I) : (v a).card ≤ d + e :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (hP a.1))
      (hQ (P.label a.1) a.2))
  obtain ⟨R, hsize, hd, he⟩ := ofTerms (I := I) (fun a ↦ (B a.1).label a.2)
    (fun a ↦ P.coeff a.1 * (B a.1).coeff a.2) v hv
  refine ⟨R, ?_, hd, ?_⟩
  · rw [hsize]
    unfold I
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Finset.sum_le_sum (s := univ) (fun t _ ↦ hs (P.label t))).trans_eq (by simp)
  intro z hz j
  have hr := P.read_correct (fun i ↦ (Q i).eval z j) hz
  rw [read_eq_sum] at hr
  rw [he, Fintype.sum_sigma]
  refine Eq.trans ?_ hr
  apply Finset.sum_congr rfl
  intro t _
  rw [eval, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  simp only [v, Sparse.monomial_union, monomial_image, B, ite_mul, zero_mul]
  split
  · unfold term monomial
    ac_rfl
  · rfl

end Table

namespace Layout

variable {p T k : ℕ} [hp : Fact p.Prime]

/-- The deterministic step of the sampling recurrence. Only the windows
for the true sample count have to be valid. -/
theorem sample_table (hT : 2 ≤ T) (hn : n ≤ 2 ^ k) (σ : Equiv.Perm (Fin n))
    (x : Fin m → Fin n) (a r : Fin (m + 1) → (dyadic p T k).plan.Slot → ℕ)
    (P : Table m (ZMod p)) {d D : ℕ} (hP : P.DegreeLE d)
    (hD : ∀ i, readCost p (r i) ≤ D) :
    ∃ R : Table n (ZMod p), R.size ≤ P.size * 2 ^ ((Nat.log 2 T + 4101) * D) ∧
      R.DegreeLE (d + D) ∧ ∀ z, P.Correct (z ∘ x) →
        (dyadic p T k).InWindows p (padding hn σ) (a (weight (z ∘ x))) (r (weight (z ∘ x))) z →
        R.Correct z := by
  choose Q hs hd he using (fun i ↦ window_table (p := p) hT hn σ (a i) (r i))
  have hs' (i) : (Q i).size ≤ 2 ^ ((Nat.log 2 T + 4101) * D) :=
    (hs i).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (hD i)))
  have hd' (i) : (Q i).DegreeLE D := fun j ↦ (hd i j).trans (hD i)
  obtain ⟨R, hsize, hdeg, hval⟩ := Table.compose P x Q hP hs' hd'
  refine ⟨R, hsize, hdeg, ?_⟩
  intro z hz hw j
  exact (hval z hz j).trans (he _ z hw j)

end Layout
end SparseCounting
