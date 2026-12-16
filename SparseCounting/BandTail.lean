import SparseCounting.MajorityTail

/-!
# Probability of leaving the central band of width q
-/

noncomputable section
namespace SparseCounting
variable {m q : ℕ} {a : ℝ}

theorem sign_upper (hm : 0 < m) (hq : 0 ≤ (q : ℝ)) :
    chance (fun z : Bits m ↦ (q : ℝ) ≤ imbalance z) ≤
      Real.exp (-((q : ℝ)^2) / (2*m)) := by
  let t := (q : ℝ) / m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ht : 0 ≤ t := div_nonneg hq hm'.le
  have he : Real.exp (-((q : ℝ)^2) / (2*m)) * Real.exp (t*q) =
      Real.exp (m * (t^2 / 2)) := by
    rw [← Real.exp_add]
    congr 1
    unfold t
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t*q))
  rw [he, chance, ← avg_mul]
  refine le_trans (avg_mono ?_) (fair_upper m t)
  intro z
  by_cases hz : (q : ℝ) ≤ imbalance z
  · rw [flag_true hz, one_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ht)
  · rw [flag_false hz, zero_mul]
    exact (Real.exp_pos _).le

theorem band_tail (hm : 0 < m) (q : ℕ) :
    chance (fun z : Bits m ↦ (q : ℝ) ≤ |imbalance z|) ≤
      2 * Real.exp (-((q : ℝ)^2) / (2*m)) := by
  let e : Equiv.Perm (Bits m) := ⟨flipBits, flipBits, flipBits_twice, flipBits_twice⟩
  let E (z : Bits m) := (q : ℝ) ≤ imbalance z
  refine le_trans (chance_mono ?_) ((chance_union E (fun z ↦ E (e z))).trans ?_)
  · intro z hz
    change (q : ℝ) ≤ imbalance z ∨ (q : ℝ) ≤ imbalance (flipBits z)
    rw [imbalance_flip]
    rw [abs_eq_max_neg] at hz
    exact le_max_iff.mp hz
  · rw [chance_equiv e, ← two_mul]
    exact mul_le_mul_of_nonneg_left (sign_upper hm (Nat.cast_nonneg q)) (by norm_num)

theorem band_error (hm : 0 < m) (ha : 1 ≤ a)
    (h : m < q ∨ 128 * (m : ℝ) * a ≤ (q : ℝ)^2) :
    chance (fun z : Bits m ↦ (q : ℝ) ≤ |imbalance z|) ≤ (2 : ℝ)^(-a)/20 := by
  rcases h with h | h
  · have hx (z : Bits m) : ¬ (q : ℝ) ≤ |imbalance z| := by
      have hw : (ones z).card ≤ m := by simpa using Finset.card_le_univ (ones z)
      have hu : ((ones z).card : ℝ) ≤ m := by exact_mod_cast hw
      have hq : (m : ℝ) < q := by exact_mod_cast h
      rw [not_le, abs_lt, imbalance]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (ones z).card]
    rw [chance_false _ hx]
    positivity
  refine (band_tail hm q).trans ?_
  have hx : -((q : ℝ)^2) / (2*m) ≤ -64*a := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [le_div_iff₀ (by norm_num), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ = 40 * Real.exp (-((q : ℝ)^2) / (2*m)) := by ring
    _ ≤ Real.exp 40 * Real.exp (-64*a) :=
      mul_le_mul (by linarith [Real.add_one_le_exp 40]) (Real.exp_le_exp.mpr hx)
        (Real.exp_pos _).le (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [Real.log_two_lt_d9]

end SparseCounting
