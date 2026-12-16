import SparseCounting.WideBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A sufficient quantitative condition for the rectangular bound

The small sizes use schoolbook multiplication. Above the cutoff it
suffices to give scaled circuits for two prime powers. The exponents
and all constants are independent of the coefficient ring.
-/

noncomputable section
namespace SparseCounting.Wide

theorem school (n m : ℕ) : Universal n m (n^2*(2*m)) := by
  unfold Universal
  refine (Builds.table (n := Fintype.card (Fin m)*(1+1)) (out n m) ?_).weaken ?_
  · rintro ⟨i,j⟩
    unfold out
    rw [Matrix.mul_apply]
    exact Builds.sum (fun k ↦ fst n m i k * snd n m k j)
      (fun k ↦ Builds.mul (.inl ⟨.inl (i,k),rfl⟩) (.inl ⟨.inr (k,j),rfl⟩))
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact le_of_eq (by ring)

/-- Each shape has one division-free trace in the free ring. -/
def Fast (α : ℝ) := ∃ C d : ℕ, ∀ n m : ℕ, 0 < n → (m : ℝ) ≤ (n : ℝ)^α →
    Universal n m (n^2*(C*(Nat.clog 2 n+1)^d))

theorem of_eventual {α : ℝ} (ha : α ≤ 1) {C d n₀ : ℕ}
    (h : ∀ n m : ℕ, n₀ ≤ n → 0 < n → (m : ℝ) ≤ (n : ℝ)^α →
      Universal n m (n^2*(C*(Nat.clog 2 n+1)^d))) : Fast α := by
  refine ⟨max C (2*n₀),d,fun n m hn hm ↦ ?_⟩
  by_cases hl : n₀ ≤ n
  · exact (h n m hl hn hm).weaken
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_max_left _ _)))
  have ht : (m : ℝ) ≤ n := by
    refine hm.trans ?_
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by exact_mod_cast hn) ha
  have hm' : m ≤ n := by exact_mod_cast ht
  refine (school n m).weaken (Nat.mul_le_mul_left _ ?_)
  exact (show 2*m ≤ max C (2*n₀) by omega).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))

/-- This is the remaining problem in scaled form, with the cost and
the two orders bounded by the same polylogarithm. -/
def ScaledFamily (α : ℝ) := ∃ n₀ C d : ℕ, ∀ n m : ℕ, n₀ ≤ n → 0 < n →
  (m : ℝ) ≤ (n : ℝ)^α → ∃ N : ℕ,
    let D := C*(Nat.clog 2 n+1)^d
    Cyclo.order 2 N ≤ D ∧ Cyclo.order 3 N ≤ D ∧
    Run n m D (Cyclo.order 2 N) ∧ Run n m D (Cyclo.order 3 N)

theorem ScaledFamily.fast {α : ℝ} (ha : α ≤ 1) (h : ScaledFamily α) : Fast α := by
  obtain ⟨n₀,C,d,h⟩ := h
  refine of_eventual ha (n₀ := n₀) (C := 13*C^4) (d := d*4) (fun n m hn hp hm ↦ ?_)
  obtain ⟨N,h₂,h₃,hx,hy⟩ := h n m hn hp hm
  have hd := (Nat.zero_le N).trans_lt (Cyclo.order_gt (by decide : 1 < 2) N)
  have ht := Run.finish (hd.trans_le h₂) h₂ h₃ hx hy
  exact ht.weaken (le_of_eq (by rw [mul_pow,pow_mul];ring))

theorem fast_172 : Fast ((43 : ℝ)/250) := by
  refine ⟨Short.Circuit.constant,5,fun n m hn hm ↦ ?_⟩
  have hc := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 250
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),
      show (43 : ℝ)/250 * (250 : ℕ) = (43 : ℕ) by norm_num,
      Real.rpow_natCast] at hc
  have hk : m^250 ≤ n^43 := by exact_mod_cast hc
  rw [mul_comm (n^2)]
  exact Universal.base hn hk

end SparseCounting.Wide
