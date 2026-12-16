import SparseCounting.NearWork

/-!
# All queries at the requested error probability
-/

noncomputable section
namespace SparseCounting.Nearest

def repeats (N d : ℕ) (β : ℝ) :=
  (⌈β⌉₊ + 2) * Nat.clog 2 N + Nat.clog 2 (d+1)

variable {N d h : ℕ} {c : ℝ}

theorem repeats_le (hd : N ≤ 2^d) (β : ℝ) :
    repeats N d β + 1 ≤ (⌈β⌉₊+3)*(d+1) := by
  have h1 := Nat.mul_le_mul_left (⌈β⌉₊+2) (Nat.clog_le_of_le_pow hd)
  have h2 : Nat.clog 2 (d+1) ≤ d := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide))
  unfold repeats
  nlinarith

theorem union_budget (hn : 2 ≤ N) (hh : h ≤ N) (β : ℝ) (d : ℕ) :
    (N:ℝ) * (h * (d+1:ℝ)) / 2^repeats N d β ≤ (N:ℝ)^(-β) := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hb := Real.rpow_le_rpow_of_exponent_le hn' (Nat.le_ceil β)
  rw [Real.rpow_natCast] at hb
  rw [Real.rpow_neg (by positivity), ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (N:ℝ) * (N * (d+1:ℝ)) * (N:ℝ)^⌈β⌉₊ := by gcongr
    _ = (N:ℝ)^(⌈β⌉₊+2) * (d+1) := by rw [pow_add]; ring
    _ ≤ _ := by
      have he : N^(⌈β⌉₊+2) * (d+1) ≤ 2^repeats N d β := by
        rw [repeats, pow_add 2, Nat.mul_comm (⌈β⌉₊+2), pow_mul]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
          (Nat.le_pow_clog (by decide) _)
      exact_mod_cast he

/-- The branch g = 1 uses no coins. -/
def plan (hn : 2 ≤ N) (hc : 1 ≤ c) (d : ℕ) (β : ℝ) : Schedule N d :=
  let g := groupSize N c
  let hg := group_bounds hn hc
  { g := g
    h := height N g
    gp := ⟨Nat.ne_of_gt hg.1⟩
    hp := ⟨Nat.succ_ne_zero _⟩
    cap := (height_bounds hn hg.1 hg.2.1).1
    r := if g = 1 then 0 else repeats N d β
    B := program d g }

theorem plan_bounds (hn : 2 ≤ N) (hc : 1 ≤ c) (hd : d = ⌈c * Real.logb 2 N⌉₊) (β : ℝ) :
    let S := plan hn hc d β
    S.g ≤ S.h ∧ S.h ≤ N ∧ S.r+1 ≤ (⌈β⌉₊+3)*(d+1) ∧
    (S.g = 1 → S.r = 0) ∧ (S.g ≠ 1 → Fits S.B S.h) ∧
    (S.g:ℝ)*S.h^2 ≤ 8*(N:ℝ)^((2:ℝ)-saving/c) := by
  intro S
  obtain ⟨hp,hs,hu,hl⟩ := group_bounds hn hc
  obtain ⟨hcap,hv,hh,hgh⟩ := height_bounds hn hp hs
  refine ⟨hgh, hh, ?_, ?_, ?_, volume hn hp hv hl⟩
  · refine le_trans ?_ (repeats_le (dimensions hn hc hd).2.1 β)
    simp only [S, plan]
    split <;> omega
  · simp only [S, plan]; exact fun hg ↦ ite_eq_left hg
  · intro hg
    change groupSize N c ≠ 1 at hg
    exact program_fits hn hc hd (by omega) hu hcap hgh

theorem witnesses [NeZero N] (hn : 2 ≤ N) (hc : 1 ≤ c) (hd : d = ⌈c * Real.logb 2 N⌉₊)
    (β : ℝ) (X Y : Data N d) :
    let S := plan hn hc d β
    chance (fun u ↦ Failure X Y (S.run X Y u)) ≤ (N:ℝ)^(-β) := by
  intro S
  rw [Schedule.failure_eq]
  by_cases hg : S.g = 1
  · rw [S.direct hg]; positivity
  have hp : 1 ≤ S.g := NeZero.pos S.g
  have ha : Accurate S.B S.g := program_accurate (g := S.g) (dimensions hn hc hd).1 (by omega)
  refine (S.risk_bound ha X Y).trans ?_
  have hr : S.r = repeats N d β := ite_eq_right hg
  rw [hr]
  exact union_budget hn (plan_bounds hn hc hd β).2.1 β d

end SparseCounting.Nearest
