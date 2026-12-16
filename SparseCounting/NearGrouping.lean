import SparseCounting.NearScale

/-!
# Finite grouping and padding estimates
-/

noncomputable section
namespace SparseCounting.Nearest

def groupSize (N : ℕ) (c : ℝ) := ⌊(N:ℝ)^(saving/c)⌋₊

def height (N g : ℕ) := (N-1)/g + 1

variable {N g h : ℕ} {c : ℝ}

theorem group_bounds (hn : 2 ≤ N) (hc : 1 ≤ c) :
    1 ≤ groupSize N c ∧ (groupSize N c)^2 ≤ N ∧
    (groupSize N c : ℝ) ≤ (N:ℝ)^(saving/c) ∧
    (N:ℝ)^(saving/c) ≤ 2 * (groupSize N c : ℝ) := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hs := saving_bounds
  have hc' : 0 < c := by linarith
  have hx := Real.one_le_rpow hn' (div_nonneg hs.1.le hc'.le)
  have hf : 1 ≤ groupSize N c := (Nat.one_le_floor_iff _).mpr hx
  have hu : (groupSize N c : ℝ) ≤ (N:ℝ)^(saving/c) := Nat.floor_le (by linarith)
  refine ⟨hf, ?_, hu, ?_⟩
  · have ha : saving/c * (↑(2:ℕ) : ℝ) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc']; push_cast; linarith [hs.2]
    have ht := pow_le_pow_left₀ (by positivity) hu 2
    rw [← Real.rpow_mul_natCast (by positivity)] at ht
    have he := ht.trans (Real.rpow_le_rpow_of_exponent_le hn' ha)
    rw [Real.rpow_one] at he
    exact_mod_cast he
  · have hl : (1:ℝ) ≤ groupSize N c := by exact_mod_cast hf
    unfold groupSize at *
    linarith [Nat.lt_floor_add_one ((N:ℝ)^(saving/c))]

theorem height_bounds (hn : 2 ≤ N) (hp : 1 ≤ g) (hg : g^2 ≤ N) :
    N ≤ g * height N g ∧ g * height N g ≤ 2*N ∧ height N g ≤ N ∧ g ≤ height N g := by
  have hg' : g ≤ N := (Nat.le_self_pow (by decide : 2 ≠ 0) g).trans hg
  have hl : N ≤ g * height N g := by
    unfold height
    have := Nat.lt_mul_div_succ (N-1) hp
    omega
  refine ⟨hl, ?_, ?_, Nat.le_of_mul_le_mul_left (by rw [← sq]; exact hg.trans hl) hp⟩
  · rw [height, Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le (N-1) g
    omega
  · unfold height
    have := Nat.div_le_self (N-1) g
    omega

theorem volume (hn : 2 ≤ N) (hp : 1 ≤ g) (hu : g*h ≤ 2*N)
    (hl : (N:ℝ)^(saving/c) ≤ 2*(g:ℝ)) :
    (g:ℝ)*h^2 ≤ 8*(N:ℝ)^((2:ℝ)-saving/c) := by
  have hh : (g:ℝ)*h ≤ 2*N := by exact_mod_cast hu
  have hg : (0:ℝ) < g := by positivity
  rw [Real.rpow_sub (by positivity), Real.rpow_two, ← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ (g:ℝ)*h^2 * (2*g) := by gcongr
    _ = 2 * ((g:ℝ)*h)^2 := by ring
    _ ≤ 2 * (2*(N:ℝ))^2 := by gcongr
    _ = _ := by ring

theorem short_height {u : ℕ} (hx : u^32 ≤ N) (hcap : N ≤ g*h) (hg : g ≤ h) :
    u^16 ≤ h := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, sq h]
  exact hx.trans (hcap.trans (Nat.mul_le_mul_right _ hg))

end SparseCounting.Nearest
