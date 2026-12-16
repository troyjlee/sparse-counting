import SparseCounting.LowerScale

/-!
# Free variables for the residue lower bound

Write H = √(n a) and D = min(q,H). For large D use the floor of
max(D,D²/a)/128 free bits and cap the accuracy at their number.
-/

noncomputable section
namespace SparseCounting
variable {m n q h : ℕ} {D H a : ℝ}

def freeCount (D a : ℝ) := ⌊max D (D^2/a) / 128⌋₊

theorem free_bounds (hd : 65536 ≤ D) (ha : 1 ≤ a) :
    let m := freeCount D a
    D ≤ 256 * (m : ℝ) ∧ D^2 ≤ 256 * m * a ∧
      (128 * (m : ℝ) ≤ D ∨ 128 * (m : ℝ) * a ≤ D^2) := by
  intro m
  have ha0 : 0 < a := by linarith
  have h := scale_floor (by norm_num : (0 : ℝ) < 128)
    (show 128 ≤ max D (D^2/a) by exact le_max_of_le_left (by linarith))
  have hu : max D (D^2/a) ≤ 256 * (m : ℝ) := by
    unfold m freeCount
    linarith [h.2.2]
  have hl : 128 * (m : ℝ) ≤ max D (D^2/a) := by
    unfold m freeCount
    linarith [h.2.1]
  exact ⟨(max_le_iff.mp hu).1, (div_le_iff₀ ha0).mp (max_le_iff.mp hu).2,
    (le_max_iff.mp hl).imp_right (fun h ↦ (le_div_iff₀ ha0).mp h)⟩

theorem free_ratio (ha : 1 ≤ a) (hH : H^2 = n*a) (hHn : H ≤ n) (hh : 0 < H)
    (hd : 0 < D) (hdH : D ≤ H)
    (hu : 128 * (m : ℝ) ≤ D ∨ 128 * (m : ℝ) * a ≤ D^2) :
    m ≤ n ∧ 128 * m * H ≤ n * D := by
  have hx : 128 * (m : ℝ) * H ≤ n * D := by
    rcases hu with hu | hu
    · exact (mul_le_mul hu hHn hh.le hd.le).trans_eq (mul_comm _ _)
    · apply le_of_mul_le_mul_right _ (by linarith : 0 < a)
      calc
        _ = 128 * m * a * H := by ring
        _ ≤ D^2 * H := mul_le_mul_of_nonneg_right hu hh.le
        _ ≤ (D * H) * H := by rw [sq]; gcongr
        _ = D * H^2 := by ring
        _ = _ := by rw [hH]; ring
  have hle : (m : ℝ) ≤ n := by
    apply le_of_mul_le_mul_right _ hh
    exact (by nlinarith [show 0 ≤ (m : ℝ)*H by positivity] : (m : ℝ)*H ≤ 128*m*H).trans
      (hx.trans (mul_le_mul_of_nonneg_left hdH (Nat.cast_nonneg _)))
  exact ⟨by exact_mod_cast hle, hx⟩

theorem free_band (hd : 0 ≤ D) (hdq : D ≤ q) (hm : 0 < m)
    (hu : 128 * (m : ℝ) ≤ D ∨ 128 * (m : ℝ) * a ≤ D^2) :
    m < q ∨ 128 * (m : ℝ) * min a (m : ℝ) ≤ (q : ℝ)^2 := by
  rcases hu with hu | hu
  · left
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    exact_mod_cast (show (m : ℝ) < q by linarith)
  · right
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
        (hu.trans (by gcongr))

theorem free_degree (ha : 1 ≤ a) (hd : 65536 ≤ D) (hdn : D ≤ n)
    (hl : D ≤ 256 * (m : ℝ)) (hl' : D^2 ≤ 256 * m * a) :
    let h := ⌊D / 65536⌋₊
    1 ≤ h ∧ 2*h ≤ n ∧ (h : ℝ) ≤ Real.sqrt (m * min a (m : ℝ))/256 ∧
      D ≤ 131072 * h := by
  intro h
  obtain ⟨hh, hh', hh''⟩ := scale_floor (by norm_num : (0 : ℝ) < 65536) hd
  have hd0 : 0 ≤ D := by linarith
  have hu : D^2 ≤ 256^2 * ((m : ℝ) * min a (m : ℝ)) := by
    rcases le_total a (m : ℝ) with h | h
    · rw [min_eq_left h]
      nlinarith [sq_nonneg D]
    · rw [min_eq_right h, ← sq, ← mul_pow]
      exact pow_le_pow_left₀ hd0 hl _
  have hs : D ≤ 256 * Real.sqrt (m * min a (m : ℝ)) := by
    have ha0 : 0 ≤ a := by linarith
    apply (sq_le_sq₀ hd0 (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hu
  change (h : ℝ) ≤ _ at hh'
  change D ≤ _ * (h : ℝ) at hh''
  refine ⟨hh, ?_, by linarith, by linarith⟩
  exact_mod_cast (show 2 * (h : ℝ) ≤ n by linarith)

end SparseCounting
