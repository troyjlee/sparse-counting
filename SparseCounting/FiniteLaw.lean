import SparseCounting.Rank
import Mathlib.Probability.Distributions.Uniform

/-!
# Finite coins and real-valued event probabilities

Use the uniform average on the actual coin spaces. The conversion back to
`failures` is exact, including equality at the target error.
-/

noncomputable section
open Finset MeasureTheory
namespace SparseCounting

open scoped Classical in
def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_true {P : Prop} (h : P) : flag P = 1 := by simp [flag, h]
theorem flag_false {P : Prop} (h : ¬P) : flag P = 0 := by simp [flag, h]
theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> simp

variable {Ω : Type*} [Fintype Ω]

def avg (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card Ω
def chance (P : Ω → Prop) : ℝ := avg (fun ω ↦ flag (P ω))

theorem avg_mul (f : Ω → ℝ) (a : ℝ) : avg (fun i ↦ f i * a) = avg f * a := by
  rw [avg, avg, ← sum_mul, div_mul_eq_mul_div]

theorem avg_sum {ι : Type*} (S : Finset ι) (f : ι → Ω → ℝ) :
    avg (fun ω ↦ ∑ i ∈ S, f i ω) = ∑ i ∈ S, avg (f i) := by
  unfold avg
  rw [sum_comm, sum_div]

theorem avg_equiv (e : Equiv.Perm Ω) (f : Ω → ℝ) : avg (f ∘ e) = avg f := by
  unfold avg
  simp only [Function.comp_apply, Equiv.sum_comp e f]

theorem chance_nonneg (P : Ω → Prop) : 0 ≤ chance P :=
  div_nonneg (sum_nonneg fun _ _ ↦ flag_nonneg _) (Nat.cast_nonneg _)

theorem chance_mono {P Q : Ω → Prop} (h : ∀ i, P i → Q i) : chance P ≤ chance Q := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  by_cases he : P i
  · rw [flag_true he, flag_true (h i he)]
  · rw [flag_false he]
    exact flag_nonneg _

theorem chance_union (P Q : Ω → Prop) :
    chance (fun i ↦ P i ∨ Q i) ≤ chance P + chance Q := by
  unfold chance avg
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  by_cases h : P i
  · rw [flag_true h, flag_true (Or.inl h)]
    exact le_add_of_nonneg_right (flag_nonneg _)
  · rw [flag_false h, zero_add]
    exact le_of_eq (congrArg flag (propext (or_iff_right h)))

theorem chance_exists {ι : Type*} [Fintype ι] (P : ι → Ω → Prop) :
    chance (fun i ↦ ∃ j, P j i) ≤ ∑ j, chance (P j) := by
  classical
  unfold chance
  rw [← avg_sum univ (fun j i ↦ flag (P j i))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  by_cases h : ∃ j, P j i
  · rw [flag_true h]
    obtain ⟨j, hj⟩ := h
    exact (flag_true hj).symm.le.trans
      (single_le_sum (f := fun j ↦ flag (P j i)) (fun _ _ ↦ flag_nonneg _) (mem_univ j))
  · rw [flag_false h]
    exact sum_nonneg fun _ _ ↦ flag_nonneg _

theorem chance_comp {β : Type*} [Fintype β] (f : Ω → β) (P : β → Prop) :
    chance (fun i ↦ P (f i)) = ∑ b, chance (fun i ↦ f i = b) * flag (P b) := by
  classical
  unfold chance
  simp_rw [← avg_mul]
  rw [← avg_sum univ (fun b i ↦ flag (f i = b) * flag (P b))]
  congr 1
  funext i
  rw [sum_eq_single (f i)]
  · simp [flag]
  · intro b _ hb
    rw [flag_false (Ne.symm hb), zero_mul]
  · simp

variable [Nonempty Ω]

theorem avg_const (x : ℝ) : avg (fun _ : Ω ↦ x) = x := by
  have h : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [avg, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ h.ne']

theorem chance_le_one (P : Ω → Prop) : chance P ≤ 1 := by
  refine (chance_mono (Q := fun _ ↦ True) (fun _ _ ↦ trivial)).trans_eq ?_
  simp only [chance, flag_true trivial, avg_const]

theorem chance_spec (P : Ω → Prop) (E : ℕ) :
    (E : ℝ) * chance P ≤ 1 ↔ E * failures P ≤ Fintype.card Ω := by
  classical
  have h : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [chance, avg, ← mul_div_assoc, div_le_iff₀ h, one_mul, failures_eq]
  simp only [flag]
  norm_cast

omit [Nonempty Ω] in
theorem chance_fst {Δ : Type*} [Fintype Δ] [Nonempty Δ] (P : Ω → Prop) :
    chance (fun a : Ω × Δ ↦ P a.1) = chance P := by
  have h : (Fintype.card Δ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold chance avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [mul_comm (Fintype.card Ω : ℝ), mul_div_mul_left _ _ h]

theorem chance_snd {Δ : Type*} [Fintype Δ] (P : Δ → Prop) :
    chance (fun a : Ω × Δ ↦ P a.2) = chance P := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold chance avg
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, sum_const,
    card_univ, nsmul_eq_mul, mul_div_mul_left _ _ h]

end SparseCounting
