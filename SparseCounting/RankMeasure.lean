import SparseCounting.FiniteCoins
import SparseCounting.MajAndLower

/-!
# Rank lower bounds for arbitrary distributions

For Walsh, the uniform number of errors is integral. For a Boolean
target, use the slack in the three-vote gate to absorb the rounding.
-/

noncomputable section
open Matrix MeasureTheory
namespace SparseCounting
variable {α β K : Type} [Fintype α] [Fintype β] [Field K]
  {F : Matrix α β K} {R : ℕ} {ε : ℝ}

def MeasureRankLE (F : Matrix α β K) (ε : ℝ) (R : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (M : Ω → Matrix α β K), (∀ i, (M i).rank ≤ R) ∧
      ∀ x y, μ.real {i | M i x y ≠ F x y} ≤ ε

theorem MeasureRankLE.round (h : MeasureRankLE F ε R) {δ : ℝ} (hd : 0 < δ) :
    PRankLE F (ε+δ) R := by
  obtain ⟨Ω,ms,μ,pm,M,hr,he⟩ := h
  obtain ⟨Δ,fi,ne,f,hf⟩ := finite_coins μ
    (fun xy : α × β ↦ fun i ↦ M i xy.1 xy.2 ≠ F xy.1 xy.2)
    (fun xy ↦ he xy.1 xy.2) hd
  exact ⟨Δ,fi,ne,M ∘ f,fun i ↦ hr _, fun x y ↦ hf (x,y)⟩

theorem MeasureRankLE.uniform [Nonempty α] [Nonempty β] (h : MeasureRankLE F ε R)
    (he : 0 ≤ ε) : UniformRankLE F ε R := by
  let m := (Fintype.card (α × β) : ℝ)
  have hm : 0 < m := by unfold m; positivity
  let δ := ((⌊ε*m⌋₊ : ℝ) + 1 - ε*m)/(2*m)
  have hd : 0 < δ := div_pos (sub_pos.mpr (Nat.lt_floor_add_one _)) (by positivity)
  obtain ⟨M,hr,hM⟩ := (h.round hd).uniform
  refine ⟨M,hr,?_⟩
  let P (xy : α × β) := M xy.1 xy.2 ≠ F xy.1 xy.2
  rw [chance_fraction,div_le_iff₀ hm] at hM ⊢
  have hu : (ε+δ)*m < (⌊ε*m⌋₊ : ℝ)+1 := by
    have hδ : 2*δ*m = (⌊ε*m⌋₊ : ℝ)+1-ε*m := by unfold δ; field_simp
    linarith [mul_pos hd hm]
  have hh : (failures P : ℝ) < (⌊ε*m⌋₊ : ℝ)+1 := hM.trans_lt hu
  have hi : failures P < ⌊ε*m⌋₊+1 := by exact_mod_cast hh
  exact (Nat.cast_le.mpr (Nat.le_of_lt_succ hi)).trans (Nat.floor_le (mul_nonneg he hm.le))

variable {G : (n : ℕ) → Matrix (Bits n) (Bits n) K}

def MeasureRankLower (G : (n : ℕ) → Matrix (Bits n) (Bits n) K) : Prop :=
  ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) (a : ℝ) (R : ℕ), N ≤ n →
    Real.logb 2 3 ≤ a → a ≤ n → MeasureRankLE (G n) ((2 : ℝ)^(-a)) R →
    Real.sqrt (n*a) ≤ C * Real.logb 2 R

theorem walsh_measure_lower (hw : WalshRigidity K) (h2 : (2 : K) ≠ 0) :
    MeasureRankLower (walsh K) := by
  obtain ⟨N,C,hC,h⟩ := walsh_uniform_lower hw h2
  exact ⟨N,C,hC,fun n a R hn ha hu hm ↦ h n a R hn ha hu (hm.uniform (by positivity))⟩

theorem LogRankLower.robust (h : LogRankLower G) (hg : ∀ n, BinaryMatrix (G n)) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) (a : ℝ) (R : ℕ), N ≤ n →
      Real.logb 2 3 ≤ a → a ≤ n → PRankLE (G n) (4/3 * (2 : ℝ)^(-a)) R →
      Real.sqrt (n*a) ≤ C * Real.logb 2 R := by
  obtain ⟨N,C,hC,h⟩ := h
  obtain ⟨L,hL⟩ := amplification (show (0 : ℝ) < 3/4 by norm_num)
  let D := C*(L+1)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨max N ⌈(4*D)^2⌉₊,2*D,by positivity,?_⟩
  intro n a R hn ha hu hp
  obtain ⟨hn,hc⟩ := max_le_iff.mp hn
  obtain ⟨d,hd,hlog⟩ := rank_round R
  have ht := hL (hg n) (by positivity) (by linarith [error_third ha]) (hp.mono le_rfl hd)
  have hl := h n a _ hn ha hu (ht.mono (by linarith) le_rfl)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_two_pow] at hl
  push_cast at hl
  have hu' : Real.sqrt (n*a) ≤ D * ((d : ℝ)+1) := by
    unfold D
    nlinarith [show 0 < C * ((d : ℝ)+1) by positivity]
  have hs : 4*D ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
  linarith [hs.trans (height_bounds ha hu).1, mul_le_mul_of_nonneg_left hlog hD.le]

theorem LogRankLower.measure (hl : LogRankLower G) (hg : ∀ n, BinaryMatrix (G n)) :
    MeasureRankLower G := by
  obtain ⟨N,C,hC,h⟩ := hl.robust hg
  refine ⟨N,C,hC,?_⟩
  intro n a R hn ha hu hp
  have hr := hp.round (show (0 : ℝ) < 2^(-a)/3 by positivity)
  exact h n a R hn ha hu (hr.mono (by linarith) le_rfl)

theorem majAnd_measure_lower (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    (hw : WalshRigidity K) : MeasureRankLower (majAnd K) :=
  (majAnd_lower p hw).measure (binary_majAnd _)

end SparseCounting
