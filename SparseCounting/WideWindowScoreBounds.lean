import SparseCounting.WideWindowScore

/-!
# A summable estimate for the score recurrence

Compare one complete cycle with the vector (t+1/2,t+1/2,t).
With p = 4n the lower increment is 1/(p+12) and the upper
increment is 1/(p+4) + 32/(p(p+4)).
-/

noncomputable section
open Real
namespace SparseCounting.Wide.Window.Score

variable {p : ℝ}

theorem gain_bounds (hp : 0 < p) : 2/(p+2) ≤ gain p ∧ gain p ≤ 2/p := by
  have h : 0 < (p+2)/p := by positivity
  constructor
  · have hl := log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [log_inv,inv_div,show p/(p+2) = 1-2/(p+2) by field_simp; ring] at hl
    unfold gain
    linarith
  · have hu := log_le_sub_one_of_pos h
    rw [show (p+2)/p-1 = 2/p by field_simp; ring] at hu
    exact hu

theorem mix_self (d x : ℝ) : mix d x x = x := by simp [mix]

theorem lower_final (hp : 4 ≤ p) (t : ℝ) :
    1/2+(t+1/(p+12)) ≤ finish p (1/2+t+2/(p+2)) (t+1/(p+2)) := by
  have hp' : 0 < p := by linarith
  have he : finish p (1/2+t+2/(p+2)) (t+1/(p+2)) =
      1/2+t+p/((p+1)*(p+2)) := by
    unfold finish mix
    field_simp
    ring
  rw [he,← add_assoc]
  apply add_le_add_right
  field_simp
  linarith

theorem lower_cycle (hp : 4 ≤ p) (t : ℝ) :
    below (bias (t+1/(p+12))) (reduced p (bias t)) := by
  have hp' : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  let y := mix (p+1) (1/2+t) (1/2+t) + gain (p-1)
  let x := mix (p+2) (1/2+t) y + gain p
  let z := mix (p+2) (mix (p-1) t (1/2+t)) y
  have hy : 1/2+t+2/(p+2) ≤ y := by
    unfold y
    rw [mix_self]
    exact add_le_add_right ((div_le_div_of_nonneg_left (by norm_num)
      (by linarith : 0 < p-1+2) (by linarith)).trans (gain_bounds hp1).1) _
  have hy0 : 1/2+t ≤ y := (le_add_of_nonneg_right (by positivity)).trans hy
  have hx : 1/2+t+2/(p+2) ≤ x := by
    refine add_le_add ?_ (gain_bounds hp').1
    simpa only [mix_self] using
      mix_mono (by linarith : 1 ≤ p+2) (le_refl (1/2+t)) hy0
  have hz : t+1/(p+2) ≤ z := by
    refine le_trans ?_ (mix_mono (by linarith : 1 ≤ p+2)
      (le_refl (mix (p-1) t (1/2+t))) hy0)
    unfold mix
    field_simp
    linarith
  exact ⟨(lower_final hp t).trans (finish_mono hp hx hz),
    (lower_final hp t).trans (finish_mono hp hy hz),
    (add_le_add_right (one_div_le_one_div_of_le (by positivity : 0 < p+2)
      (by linarith : p+2 ≤ p+12)) t).trans hz⟩

theorem upper_final (hp : 4 ≤ p) (t : ℝ) :
    finish p (1/2+t+2/(p-2)) (t+1/(p-2)) ≤
      1/2+(t+(1/(p+4)+32/(p*(p+4)))) := by
  have hp' : 0 < p := by linarith
  have hp2 : 0 < p-2 := by linarith
  have he : finish p (1/2+t+2/(p-2)) (t+1/(p-2)) =
      1/2+t+(p^2+8*p+8)/((p+1)*(p+4)*(p-2)) := by
    unfold finish mix
    field_simp
    ring
  rw [he,← add_assoc]
  apply add_le_add_right
  field_simp
  nlinarith [mul_nonneg (by linarith : 0 ≤ p-4) hp'.le]

theorem upper_cycle (hp : 4 ≤ p) (t : ℝ) :
    below (reduced p (bias t)) (bias (t+(1/(p+4)+32/(p*(p+4))))) := by
  have hp' : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hp2 : 0 < p-2 := by linarith
  let y := mix (p+1) (1/2+t) (1/2+t) + gain (p-1)
  let x := mix (p+2) (1/2+t) y + gain p
  let z := mix (p+2) (mix (p-1) t (1/2+t)) y
  have hy1 : y ≤ 1/2+t+2/(p-1) := by
    unfold y
    rw [mix_self]
    exact add_le_add_right (gain_bounds hp1).2 _
  have hy := hy1.trans (add_le_add_right
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hp2 (by linarith)) _)
  have hx : x ≤ 1/2+t+2/(p-2) := by
    refine (add_le_add (mix_mono (by linarith : 1 ≤ p+2) (le_refl (1/2+t)) hy1)
      ((gain_bounds hp').2.trans (div_le_div_of_nonneg_left (by norm_num) hp1
        (by linarith)))).trans ?_
    unfold mix
    field_simp
    linarith
  have hz : z ≤ t+1/(p-2) := by
    refine (mix_mono (by linarith : 1 ≤ p+2)
      (le_refl (mix (p-1) t (1/2+t))) hy1).trans ?_
    unfold mix
    field_simp
    linarith
  refine ⟨(finish_mono hp hx hz).trans (upper_final hp t),
    (finish_mono hp hy hz).trans (upper_final hp t),hz.trans ?_⟩
  change t+1/(p-2) ≤ t+(1/(p+4)+32/(p*(p+4)))
  apply add_le_add_right
  field_simp
  linarith

end SparseCounting.Wide.Window.Score
