import SparseCounting.RankMasks
import SparseCounting.RankLower

/-!
# Lower bound for majority of ANDs in prime characteristic

Use the Walsh estimate at r = floor(n/4) and precision b clipped to
[16,r]. The masking budget and the number of amplification rounds are
uniform in the original precision.
-/

noncomputable section
namespace SparseCounting
variable {n r L : ℕ} {a b : ℝ}

def comparisonFactor (L : ℕ) : ℝ := (2 : ℝ)^(-(16 : ℝ)) / (4*L)

theorem comparison_error (hl : 0 < L) (hb : b ≤ a+16) :
    let ε := comparisonFactor L * 2^(-a)
    (L : ℝ) * (ε+ε) ≤ (2 : ℝ)^(-b)/2 := by
  have h : (L : ℝ) ≠ 0 := by positivity
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (boost_error hb) (by norm_num : (0:ℝ) ≤ 2))
  unfold comparisonFactor
  field_simp
  ring

theorem reduction_scale {k : ℕ} (hk : 1 ≤ k) (hr : 16 ≤ r) (hn : n ≤ k*r)
    (ha : Real.logb 2 3 ≤ a) (hu : a ≤ n) :
    ∃ b : ℝ, 16 ≤ b ∧ b ≤ r ∧ b ≤ a+16 ∧ Real.sqrt (n*a) ≤ k*Real.sqrt (r*b) := by
  have hr' : (16 : ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (n : ℝ) ≤ k*(r : ℝ) := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let b := min (r : ℝ) (max 16 a)
  have hb : 16 ≤ b := le_min hr' (le_max_left _ _)
  have h0 : 1 ≤ a := log_three_bounds.1.trans ha
  refine ⟨b,hb,min_le_left _ _,(min_le_right _ _).trans (max_le (by linarith) (by linarith)),?_⟩
  have hab : a ≤ k*b := by
    unfold b
    rcases min_choice (r : ℝ) (max 16 a) with h | h <;> rw [h]
    · exact hu.trans hn'
    · exact (le_max_right (16 : ℝ) a).trans (le_mul_of_one_le_left (by linarith [le_max_left (16 : ℝ) a]) hk')
  calc
    _ ≤ Real.sqrt ((k : ℝ)^2*(r*b)) := Real.sqrt_le_sqrt (by
      nlinarith [mul_le_mul hn' hab (by linarith) (by positivity)])
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

theorem majAnd_bit_lower (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    (hw : WalshRigidity K) :
    BitLower (majAnd K) := by
  obtain ⟨N,L,hl,hm⟩ := rank_masks p K
  have hη : 0 < comparisonFactor L := by unfold comparisonFactor; positivity
  obtain ⟨T,ht⟩ := amplification hη
  refine ⟨4*(N+16), 112*((Nat.clog 2 L : ℝ)+T+1), by positivity, ?_⟩
  intro n a d hn ha hu h
  let r := n/4
  have hr : 16 ≤ r := by unfold r; omega
  obtain ⟨b,hb,hbr,hba,hs⟩ := reduction_scale (by decide : 1 ≤ 8) hr (by unfold r; omega) ha hu
  obtain ⟨q,v,hv,hc,hp⟩ := hm r b (by unfold r; omega) hb
  have hM := ht (binary_majAnd _ _) (by positivity) ((error_third ha).trans (by norm_num)) h
  have hW := walsh_from_majority (by unfold r; omega : 4*r ≤ n) (by omega) (by linarith : 1 ≤ b)
    hc hp hM (by positivity) (comparison_error hl hba)
  have hlow := hw.bits hb hbr hW
  push_cast at hlow
  push_cast at hs
  have hdiff : Real.sqrt (r*b) ≤ 14 * (Nat.clog 2 L + ((T : ℝ)*(d+1) + 1)) := by
    linarith [Real.sqrt_nonneg ((r : ℝ)*b)]
  refine hs.trans ?_
  nlinarith [show (0 : ℝ) ≤ (Nat.clog 2 L : ℝ)*d by positivity]

theorem majAnd_lower (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    (hw : WalshRigidity K) :
    LogRankLower (majAnd K) :=
  (majAnd_bit_lower p hw).to_log

end SparseCounting
