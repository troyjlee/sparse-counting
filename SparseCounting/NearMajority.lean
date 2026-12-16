import SparseCounting.Average

/-!
# Amplifying independent threshold tests

The exponential moment uses 16 for a mistake and 1 for a correct
answer. Its average is at most 2, while a wrong majority costs 4^r.
-/

noncomputable section
open Finset
namespace SparseCounting.Nearest

variable {Ω : Type} [Fintype Ω] {r : ℕ}

theorem avg_power (f : Ω → ℝ) :
    avg (fun w : Fin r → Ω ↦ ∏ i, f (w i)) = (avg f)^r := by
  rw [avg, ← Fintype.prod_sum (κ := fun _ : Fin r ↦ Ω) (fun _ ↦ f)]
  simp [avg, div_pow]

theorem chance_all (P : Ω → Prop) :
    chance (fun w : Fin r → Ω ↦ ∀ i, P (w i)) = (chance P)^r := by
  classical
  unfold chance
  rw [← avg_power]
  congr 1
  funext w
  simp [flag, prod_boole]

def vote (v : Fin r → Prop) : Prop := r < 2 * failures v

theorem vote_wrong (v : Fin r → Prop) (b : Prop) (h : vote v ≠ b) :
    r ≤ 2 * failures (fun i ↦ v i ≠ b) := by
  classical
  have hc : failures v + failures (fun i ↦ ¬ v i) = r := by
    simp [failures, card_filter_add_card_filter_not]
  unfold vote at h
  by_cases hb : b
  · simp only [ne_eq, eq_iff_iff, hb, iff_true] at h ⊢
    omega
  · simp only [ne_eq, eq_iff_iff, hb, iff_false, not_not] at h ⊢
    exact h.le

variable [Nonempty Ω]

theorem majority_tail (P : Ω → Prop) (hp : chance P ≤ 1/16) :
    chance (fun w : Fin r → Ω ↦ r ≤ 2 * failures (fun i ↦ P (w i))) ≤ 1 / 2^r := by
  classical
  let f (x : Ω) : ℝ := if P x then 16 else 1
  have hav : avg f ≤ 2 := by
    have he : f = fun x ↦ 1 + flag (P x) * 15 := by
      funext x
      by_cases h : P x <;> norm_num [f, flag, h]
    rw [he, avg_add, avg_const, avg_mul]
    unfold chance at hp
    linarith
  have hm (w : Fin r → Ω) :
      flag (r ≤ 2 * failures (fun i ↦ P (w i))) * (4:ℝ)^r ≤ ∏ i, f (w i) := by
    by_cases h : r ≤ 2 * failures (fun i ↦ P (w i))
    · rw [flag_true h, one_mul]
      refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) h).trans_eq ?_
      rw [pow_mul]
      norm_num [f, prod_ite, failures]
    · rw [flag_false h, zero_mul]
      exact prod_nonneg fun i _ ↦ by unfold f; split <;> norm_num
  have hu := avg_mono hm
  rw [avg_mul, avg_power] at hu
  have hf : 0 ≤ avg f :=
    div_nonneg (sum_nonneg fun _ _ ↦ by unfold f; split <;> norm_num) (by positivity)
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ) < 4^r)).mp
  refine (hu.trans (pow_le_pow_left₀ hf hav r)).trans_eq ?_
  rw [show (4:ℝ) = 2*2 by norm_num, mul_pow]
  field_simp

theorem amplify (v : Ω → Prop) (b : Prop) (hv : chance (fun x ↦ v x ≠ b) ≤ 1/16) :
    chance (fun w : Fin r → Ω ↦ vote (fun i ↦ v (w i)) ≠ b) ≤ 1 / 2^r := by
  refine le_trans ?_ (majority_tail (r := r) (fun x ↦ v x ≠ b) hv)
  exact chance_mono fun w he ↦ vote_wrong (fun i ↦ v (w i)) b he

end SparseCounting.Nearest
