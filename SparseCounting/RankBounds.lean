import SparseCounting.RankMeasure

/-!
# Matching upper and lower bounds in the same probability model
-/

noncomputable section
open Matrix Finset MeasureTheory
open scoped ENNReal
namespace SparseCounting
variable {α β K : Type} [Fintype α] [Fintype β] [Field K]
  {F : Matrix α β K} {R : ℕ} {ε : ℝ}

omit [Fintype α] in
theorem PRankLE.to_measure (h : PRankLE F ε R) : MeasureRankLE F ε R := by
  classical
  obtain ⟨Ω,fi,ne,M,hr,he⟩ := h
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  let μ : Measure Ω := (Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count
  have hm : IsProbabilityMeasure μ := by
    constructor
    unfold μ
    rw [Measure.smul_apply, smul_eq_mul, ← coe_univ, Measure.count_apply_finset, card_univ]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by finiteness)
  refine ⟨Ω,inferInstance,μ,hm,M,hr,?_⟩
  intro x y
  refine le_trans (le_of_eq ?_) (he x y)
  let P (i : Ω) := M i x y ≠ F x y
  have hs : {i | P i} = ↑(univ.filter P) := by ext; simp
  change μ.real {i | P i} = chance P
  rw [Measure.real_def,hs,Measure.smul_apply,smul_eq_mul,Measure.count_apply_finset,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    chance_fraction,div_eq_mul_inv,mul_comm]
  have hf : (univ.filter P).card = failures P := by
    apply congrArg Finset.card
    ext i
    simp
  rw [hf]

theorem walsh_measure_iff (K : Type) [Field K] (n : ℕ) (he : 0 ≤ ε) (R : ℕ) :
    UniformRankLE (walsh K n) ε R ↔ MeasureRankLE (walsh K n) ε R :=
  ⟨fun h ↦ ((walsh_uniform_iff _ _ _).mp h).to_measure, fun h ↦ h.uniform he⟩

def SharpRank (G : (n : ℕ) → Matrix (Bits n) (Bits n) K) : Prop :=
  MeasureRankLower G ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a : ℝ), 1 ≤ a →
      ∃ d : ℕ, (d : ℝ) ≤ C * Real.sqrt (n*a) ∧ MeasureRankLE (G n) ((2 : ℝ)^(-a)) (2^d)

/-- Theorem 8 for the two binary-input families, conditional only on
the Walsh estimate in the same field. -/
theorem rank_bounds (p : ℕ) [Fact p.Prime] [CharP K p] (h2 : (2 : K) ≠ 0)
    (hw : WalshRigidity K) : SharpRank (majAnd K) ∧ SharpRank (walsh K) := by
  obtain ⟨C,hC,h⟩ := rank_upper p K
  refine ⟨⟨majAnd_measure_lower p hw,C,hC,?_⟩,⟨walsh_measure_lower hw h2,C,hC,?_⟩⟩
  · intro n a ha
    obtain ⟨d,hd,hm,_⟩ := h n a ha
    exact ⟨d,hd,hm.to_measure⟩
  · intro n a ha
    obtain ⟨d,hd,_,hw⟩ := h n a ha
    exact ⟨d,hd,hw.to_measure⟩

end SparseCounting
