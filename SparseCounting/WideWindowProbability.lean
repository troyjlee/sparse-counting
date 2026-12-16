import SparseCounting.WideWindowShape
import SparseCounting.WideWindowScore

/-!
# Rational branch probabilities and the exact local score

Input sharing uses the physical output dimensions of all children.
Output sharing uses the uniform distribution on the children.
-/

noncomputable section
open Finset Real
namespace SparseCounting.Wide.Window.Step

variable (e : Step)

def prob (i : e.Index) : ℚ :=
  if e.shared = .Z then 1/(e.c+2 : ℚ)
  else ((e.child i).dim .Z:ℚ)/((e.c:ℚ) * e.parent.dim .Z)

def entropy := -∑ i : e.Index, (e.prob i:ℝ) * log (e.prob i)

def charge := if e.shared = .Z then e.entropy - log e.c else 0

def nextScore (x y : ℝ) :=
  (∑ i : e.Index, (e.prob i:ℝ) * e.select x y i) + e.charge

theorem prob_pos (i : e.Index) : 0 < e.prob i := by
  have hc := e.c_pos
  obtain ⟨hp,hu,hv⟩ := e.dim_pos .Z
  have hj : 0 < (e.child i).dim .Z := by
    cases i with
    | none => exact hv
    | some _ => exact hu
  unfold prob
  split <;> positivity

theorem prob_sum : ∑ i : e.Index, e.prob i = 1 := by
  have hc := e.c_pos
  by_cases h : e.shared = .Z
  · simp only [prob,ite_eq_left h,sum_const,card_univ,e.arity,nsmul_eq_mul]
    push_cast
    field_simp
  · have hp := (e.dim_pos .Z).1
    simp only [prob,ite_eq_right h]
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul,← Nat.cast_sum,e.child_total (Ne.symm h),Nat.cast_mul]
    exact mul_inv_cancel₀ (by positivity)

theorem prob_sum_real : ∑ i : e.Index, (e.prob i:ℝ) = 1 := by
  exact_mod_cast e.prob_sum

theorem charge_output (h : e.shared = .Z) : e.charge = Score.gain e.c := by
  have hc : (0:ℝ) < e.c := by exact_mod_cast e.c_pos
  have hent : e.entropy = log (e.c+2 : ℝ) := by
    simp only [entropy,prob,ite_eq_left h,sum_const,card_univ,e.arity,nsmul_eq_mul]
    push_cast
    rw [one_div,log_inv]
    field_simp
  rw [charge,ite_eq_left h,hent,Score.gain,log_div (by positivity) hc.ne']

theorem select_score (x y : ℝ) :
    e.nextScore x y = (1 - (e.prob none:ℝ))*x + (e.prob none:ℝ)*y + e.charge := by
  have he (i : e.Index) : (e.prob i:ℝ) * e.select x y i =
      (e.prob i:ℝ) * x + if i = none then (e.prob none:ℝ) * (y-x) else 0 := by
    cases i <;> simp [select]
    ring
  unfold nextScore
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul, prob_sum_real]
  simp only [sum_ite_eq',mem_univ,ite_true]
  ring

theorem next_output (h : e.shared = .Z) (x y : ℝ) :
    e.nextScore x y = Score.output e.c x y := by
  rw [select_score,e.charge_output h]
  simp [prob,h,Score.output]

theorem next_input (h : e.shared ≠ .Z) (x y : ℝ) :
    e.nextScore x y =
      Score.input e.c (e.ordinary.dim .Z) (e.switched.dim .Z) x y := by
  rw [select_score,charge,ite_eq_right h,add_zero]
  simp [prob,h,(e.z_increment h).2,child,select,Score.input]

end SparseCounting.Wide.Window.Step
