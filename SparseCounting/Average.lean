import SparseCounting.FiniteLaw

/-!
# Finite averages for lower bounds
-/
noncomputable section
open Finset
namespace SparseCounting

variable {Ω Δ : Type*} [Fintype Ω] [Fintype Δ]

theorem avg_mono {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ h i) (Nat.cast_nonneg _)

theorem avg_add (f g : Ω → ℝ) : avg (fun i ↦ f i + g i) = avg f + avg g := by
  rw [avg, sum_add_distrib, add_div]
  rfl

theorem avg_swap (f : Ω → Δ → ℝ) :
    avg (fun i ↦ avg (f i)) = avg (fun j ↦ avg (fun i ↦ f i j)) := by
  unfold avg
  rw [← sum_div, ← sum_div, sum_comm, div_right_comm]

theorem chance_swap (P : Ω → Δ → Prop) :
    avg (fun i ↦ chance (P i)) = avg (fun j ↦ chance (fun i ↦ P i j)) :=
  avg_swap (fun i j ↦ flag (P i j))

theorem chance_fraction (P : Ω → Prop) :
    chance P = (failures P : ℝ) / Fintype.card Ω := by
  classical
  rw [failures_eq, chance, avg]
  simp [flag]

theorem chance_equiv (e : Equiv.Perm Ω) (P : Ω → Prop) :
    chance (fun i ↦ P (e i)) = chance P := avg_equiv e (fun i ↦ flag (P i))

theorem chance_true [Nonempty Ω] (P : Ω → Prop) (h : ∀ i, P i) : chance P = 1 := by
  simp only [chance, flag_true (h _), avg_const]

theorem chance_false (P : Ω → Prop) (h : ∀ i, ¬ P i) : chance P = 0 := by
  simp [chance, avg, flag_false (h _)]

theorem chance_compl [Nonempty Ω] (P : Ω → Prop) :
    chance (fun i ↦ ¬ P i) = 1 - chance P := by
  rw [eq_sub_iff_add_eq, chance, chance, ← avg_add]
  have h (i) : flag (¬ P i) + flag (P i) = 1 := by by_cases hi : P i <;> simp [flag, hi]
  simp only [h, avg_const]

theorem avg_cauchy (P : Ω → Prop) (f : Ω → ℝ) :
    avg (fun i ↦ flag (P i) * f i) ^ 2 ≤ chance P * avg (fun i ↦ (f i)^2) := by
  have hf (i : Ω) : flag (P i) ^ 2 = flag (P i) := by by_cases h : P i <;> simp [flag, h]
  unfold chance avg
  rw [div_pow, div_mul_div_comm, ← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa only [hf] using sum_mul_sq_le_sq_mul_sq univ (fun i ↦ flag (P i)) f

theorem chance_exists_le {ι : Type*} [Fintype ι] (P : ι → Ω → Prop) {a : ℝ}
    (h : ∀ u, chance (P u) ≤ a) :
    chance (fun i ↦ ∃ u, P u i) ≤ Fintype.card ι * a := by
  refine (chance_exists P).trans ?_
  exact (sum_le_sum (s := univ) (fun i _ ↦ h i)).trans_eq (by simp)

end SparseCounting
