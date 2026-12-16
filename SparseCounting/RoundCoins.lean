import SparseCounting.FiniteTests

/-!
# Rounding finite distributions to uniform coins

Round each mass up after multiplying by the same large integer.
The normalization can only decrease the resulting error bound.
-/

noncomputable section
open Finset
namespace SparseCounting

theorem round_coins {S : Type} [Fintype S] (w : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hs : ∑ s, w s = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Δ : Type) (_ : Fintype Δ) (_ : Nonempty Δ) (f : Δ → S),
      ∀ P : S → Prop, chance (fun j ↦ P (f j)) ≤ (∑ s, w s * flag (P s)) + δ := by
  obtain ⟨T,hT⟩ := exists_nat_gt (Fintype.card S / δ)
  have h0 : (0 : ℝ) < T := lt_of_le_of_lt (by positivity) hT
  have ht := (div_lt_iff₀ hδ).mp hT
  let k (s : S) := ⌈T * w s⌉₊
  let Δ := Σ s, Fin (k s)
  have hc : (Fintype.card Δ : ℝ) = ∑ s, (k s : ℝ) := by
    simp [Δ,Fintype.card_sigma]
  have hl : (T : ℝ) ≤ Fintype.card Δ := by
    rw [hc]
    calc
      _ = ∑ s, T * w s := by rw [← mul_sum,hs,mul_one]
      _ ≤ _ := sum_le_sum fun _ _ ↦ Nat.le_ceil _
  have hne : Nonempty Δ := Fintype.card_pos_iff.mp (Nat.cast_pos.mp (h0.trans_le hl))
  refine ⟨Δ,inferInstance,hne,Sigma.fst,?_⟩
  intro P
  have hu (s : S) : (k s : ℝ)*flag (P s) ≤ T * (w s * flag (P s)) + 1 := by
    by_cases h : P s
    · rw [flag_true h,mul_one,mul_one]
      exact (Nat.ceil_lt_add_one (mul_nonneg h0.le (hw s))).le
    · simp [flag_false h]
  have hp : 0 ≤ ∑ s, w s * flag (P s) :=
    sum_nonneg (fun i _ ↦ mul_nonneg (hw i) (flag_nonneg _))
  rw [chance,avg,div_le_iff₀ (h0.trans_le hl),mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (by positivity))
  rw [Fintype.sum_sigma]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (sum_le_sum (s := univ) (fun i _ ↦ hu i)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one,mul_add]
  exact add_le_add le_rfl ht.le

end SparseCounting
