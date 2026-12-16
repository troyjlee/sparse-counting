import SparseCounting.TreeMGF
import SparseCounting.Windows

/-!
# Independent product law on the original Boolean cube

The independent coordinates may have different biases. A permutation merely
changes the order of the factors and every padded coordinate is fixed.
-/

open MeasureTheory ProbabilityTheory Finset

namespace SparseCounting

/-- Adjoining any number of fixed zeros preserves mutual independence. -/
theorem indep_append_zero {I J Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : I → Ω → ℕ} (hi : iIndepFun X μ) :
    iIndepFun (Sum.elim X (fun _ : J ↦ fun _ ↦ 0)) μ := by
  classical
  let f := Sum.elim X (fun _ : J ↦ fun _ ↦ 0)
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S sets hs
  by_cases hz : ∀ j ∈ S.toRight, 0 ∈ sets (.inr j)
  · have he : (⋂ i ∈ S, f i ⁻¹' sets i) =
        ⋂ i ∈ S.toLeft, X i ⁻¹' sets (.inl i) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      constructor
      · exact fun h i hi ↦ h (.inl i) (mem_toLeft.mp hi)
      · rintro h (i | j) hmem
        · exact h i (mem_toLeft.mpr hmem)
        · exact hz j (mem_toRight.mpr hmem)
    have hp : (∏ j ∈ S.toRight, μ (f (.inr j) ⁻¹' sets (.inr j))) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      change μ ((fun _ : Ω ↦ 0) ⁻¹' sets (.inr j)) = 1
      rw [Set.preimage_const_of_mem (hz j hj), measure_univ]
    change μ (⋂ i ∈ S, f i ⁻¹' sets i) = ∏ i ∈ S, μ (f i ⁻¹' sets i)
    rw [he]
    conv_rhs => rw [← toLeft_disjSum_toRight (u := S)]
    rw [prod_disjSum, hp, mul_one]
    exact hi.measure_inter_preimage_eq_mul S.toLeft
      (sets := fun i ↦ sets (.inl i)) (fun i him ↦ hs _ (mem_toLeft.mp him))
  · push Not at hz
    obtain ⟨j, hj, hbad⟩ := hz
    have hn : μ (f (.inr j) ⁻¹' sets (.inr j)) = 0 := by
      change μ ((fun _ : Ω ↦ 0) ⁻¹' sets (.inr j)) = 0
      rw [Set.preimage_const_of_notMem hbad, measure_empty]
    rw [Finset.prod_eq_zero (mem_toRight.mp hj) hn]
    exact measure_mono_null (Set.iInter_subset_of_subset (.inr j)
      (Set.iInter_subset _ (mem_toRight.mp hj))) hn

theorem padding_indep {n N : ℕ} (hn : n ≤ N) (σ : Equiv.Perm (Fin n))
    {μ : Measure (Bits n)} [IsProbabilityMeasure μ]
    (hi : iIndepFun (fun (i : Fin n) (z : Bits n) ↦ z i) μ) :
    iIndepFun (fun i ↦ wire (padding hn σ i)) μ := by
  let e : Fin n ⊕ Fin (N - n) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn))
  have h : iIndepFun (fun i ↦ wire (some (σ i))) μ :=
    (hi.precomp σ.injective).comp (fun _ (b : Bool) ↦ if b then 1 else (0 : ℕ))
      (fun _ ↦ measurable_of_countable _)
  have h' := (indep_append_zero (J := Fin (N - n)) h).precomp e.symm.injective
  apply h'.congr
  intro i
  apply ae_of_all
  intro z
  change Sum.elim (fun j ↦ wire (some (σ j))) (fun _ ↦ fun _ ↦ 0) (e.symm i) z =
    wire (Sum.elim (some ∘ σ) (fun _ ↦ none) (e.symm i)) z
  cases e.symm i <;> rfl

/-- Lemma 4's scales apply directly to the stored variables in `CenteredAt`.
In particular ν may be the same Bernoulli law at all n coordinates. -/
theorem Layout.padded_mgf {n p k : ℕ} [hp : Fact p.Prime] (T : ℕ) (hn : n ≤ 2 ^ k)
    (σ : Equiv.Perm (Fin n)) (ν : Fin n → Measure Bool) [∀ i, IsProbabilityMeasure (ν i)]
    (j : (Layout.dyadic p T k).plan.Slot) :
    CenteredMGF (Measure.pi ν) (fun z ↦ ((Layout.dyadic p T k).value (padding hn σ) j z : ℝ))
      ((Layout.dyadic p T k).plan.sigma k j) := by
  have hi : iIndepFun (fun (i : Fin n) (z : Bits n) ↦ z i) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  exact Layout.dyadic_scales p T k (fun i ↦ wire (padding hn σ i))
    (fun _ ↦ measurable_of_countable _) (padding_indep hn σ hi) (fun _ ↦ wire_le _) j

end SparseCounting
