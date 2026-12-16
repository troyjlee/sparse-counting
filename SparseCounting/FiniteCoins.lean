import SparseCounting.RoundCoins

/-!
# Reducing arbitrary randomness to uniform samples

There are finitely many tests. Their measurable covers partition the
sample space into finitely many patterns. We only need a representative
from each pattern that actually occurs.
-/

noncomputable section
open Finset MeasureTheory
namespace SparseCounting

theorem finite_coins {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bad : I → Ω → Prop) {ε δ : ℝ}
    (h : ∀ i, μ.real {ω | bad i ω} ≤ ε) (hδ : 0 < δ) :
    ∃ (Δ : Type) (_ : Fintype Δ) (_ : Nonempty Δ) (f : Δ → Ω),
      ∀ i, chance (fun j ↦ bad i (f j)) ≤ ε+δ := by
  classical
  let E (i : I) := toMeasurable μ {ω | bad i ω}
  let code (ω : Ω) (i : I) := decide (ω ∈ E i)
  let S := Set.range code
  let A (s : S) := {ω | code ω = s.val}
  have hm (s : S) : MeasurableSet (A s) := by
    have he : A s = ⋂ i, {ω | code ω i = s.val i} := by
      ext ω
      simp only [A, Set.mem_ofPred_eq,Set.mem_iInter,funext_iff]
    rw [he]
    apply MeasurableSet.iInter
    intro i
    cases s.val i
    · have hc : {ω | code ω i = false} = (E i)ᶜ := by ext; simp [code]
      rw [hc]
      exact (measurableSet_toMeasurable _ _).compl
    · have hc : {ω | code ω i = true} = E i := by ext; simp [code]
      rw [hc]
      exact measurableSet_toMeasurable _ _
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro s t hst
    exact Set.disjoint_left.mpr fun _ hs ht ↦ hst (Subtype.ext (Eq.trans (Eq.symm hs) ht))
  let w (s : S) := μ.real (A s)
  have hs : ∑ s, w s = 1 := by
    have hf : ⋃ s, A s = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ Set.mem_iUnion.mpr ⟨⟨code ω,ω,rfl⟩,rfl⟩
    rw [← measureReal_iUnion_fintype hd hm, hf, probReal_univ]
  obtain ⟨Δ,fi,ne,g,hg⟩ := round_coins w (fun _ ↦ measureReal_nonneg) hs hδ
  let rep (s : S) := Classical.choose s.property
  have hr (s : S) : code (rep s) = s.val := Classical.choose_spec s.property
  refine ⟨Δ,fi,ne,rep ∘ g,?_⟩
  intro i
  let P (s : S) := bad i (rep s)
  refine (hg P).trans (add_le_add ?_ le_rfl)
  let B := univ.filter P
  have hsub : (⋃ s ∈ B, A s) ⊆ E i := by
    intro ω hω
    obtain ⟨s,hs,hω⟩ := Set.mem_iUnion₂.mp hω
    have hb : rep s ∈ E i := subset_toMeasurable μ {ω | bad i ω} (mem_filter.mp hs).2
    have hc : code ω i = code (rep s) i := congrFun (Eq.trans hω (hr s).symm) i
    simpa [code,hb] using hc
  have hu : ∑ s, w s * flag (P s) = μ.real (⋃ s ∈ B, A s) := by
    rw [measureReal_biUnion_finset (fun _ _ _ _ h ↦ hd h) (fun s _ ↦ hm s)]
    unfold B
    rw [sum_filter]
    apply sum_congr rfl
    intro s _
    by_cases hp : bad i (rep s) <;> simp [P,hp,w,flag]
  rw [hu]
  refine (measureReal_mono hsub).trans ?_
  unfold E
  rw [Measure.real_def, measure_toMeasurable]
  exact h i

end SparseCounting
