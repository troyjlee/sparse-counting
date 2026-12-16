import SparseCounting.WideTypeParams

/-!
# Finite errors at individual polynomial tree nodes

The local loss in output area is always nonnegative. The two signed
volume errors and the area loss are all bounded by the same explicit
multiple of log(M+1), independent of the reaches and of the chosen node.
-/

noncomputable section
open Finset Real
namespace SparseCounting.Wide.Window.Tree

variable {s : Shape} (t : Tree s)

def overhead (u : ℕ) := 2*t.arity + u + 2
def error (u : ℕ) := Fintype.card t.Node * t.overhead u
def allowance (M u : ℕ) := (t.overhead u : ℝ) * log ((M : ℝ) + 1)

def loss (M u : ℕ) (j : t.Node) :=
  if (t.step j).shared = .Z then log (t.grid M u j) - log (t.h M j)
  else log (t.grid M u j) - log (t.volume M u j) +
    (t.m M j * (t.step j).entropy - log (t.h M j))

def shiftIn (M u : ℕ) (j : t.Node) :=
  if (t.step j).shared = .Z then 0
  else log (t.volume M u j) - (1 + 1/(u : ℝ)) * (t.m M j * (t.step j).entropy)

def shiftOut (M u : ℕ) (j : t.Node) :=
  if (t.step j).shared = .Z then
    log (t.volume M u j) - (1 - 1/(u : ℝ)) * (t.m M j * (t.step j).entropy)
  else 0

theorem allowance_nonneg (M u : ℕ) : 0 ≤ t.allowance M u :=
  mul_nonneg (by positivity) (log_nonneg (by simp))

variable {t} {M u : ℕ}

private theorem log_succ_nonneg (M : ℕ) : 0 ≤ log ((M : ℝ) + 1) := log_nonneg (by simp)

private theorem log_le_succ {n M : ℕ} (hn : n ≤ M) :
    log ((n : ℝ) + 1) ≤ log ((M : ℝ) + 1) :=
  log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr hn) _)

namespace Valid

variable (g : t.Valid M u)
include g

theorem log_M : log M ≤ log ((M : ℝ) + 1) :=
  log_le_log (by exact_mod_cast Nat.zero_lt_one.trans g.hM) (by simp)

theorem log_three : log 3 ≤ log ((M : ℝ) + 1) :=
  log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ M + 1 from Nat.succ_le_succ g.hM))

theorem type_error (j : t.Node) :
    0 ≤ t.m M j * (t.step j).entropy - log (t.h M j) ∧
    t.m M j * (t.step j).entropy - log (t.h M j) ≤ t.arity * log ((M : ℝ) + 1) := by
  obtain ⟨hl, hu⟩ := log_h g.hd j
  refine ⟨sub_nonneg.mpr hu, (sub_le_comm.mp hl).trans ?_⟩
  refine mul_le_mul ?_ (log_le_succ (m_le g.hd j)) (log_succ_nonneg _) (by positivity)
  exact_mod_cast ((t.step j).arity.le.trans (t.arity_le j))

private theorem volume_error (j : t.Node) :
    |log (t.volume M u j) - (t.axis u j : ℝ) / u * (t.m M j * (t.step j).entropy)| ≤
      t.allowance M u := by
  obtain ⟨hl, hh⟩ := Digits.log_V g.hM g.hu (h_pos g.hd j) (t.axis u j)
  have ht : (t.axis u j : ℝ) ≤ u + (1 : ℝ) := by exact_mod_cast t.axis_le u j
  have hu : 1 ≤ (u : ℝ) := by exact_mod_cast g.hu
  have hp : 0 < (u : ℝ) := by linarith only [hu]
  have hr : 0 ≤ (t.axis u j : ℝ) / u := by positivity
  have hr' : (t.axis u j : ℝ) / u ≤ 2 := by
    rw [div_le_iff₀ hp]
    linarith only [hu, ht]
  obtain ⟨hlo, hhi⟩ := g.type_error j
  have he := mul_le_mul hr' hhi hlo (by norm_num)
  have he' := mul_nonneg hr hlo
  have hμ := log_succ_nonneg M
  have hδ := mul_le_mul ht g.log_M (log_natCast_nonneg M) (by positivity)
  have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) u) hμ
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) t.arity) hμ
  unfold allowance overhead volume
  push_cast
  apply abs_le.mpr
  constructor
  · linarith only [hl, he, h₁, hμ]
  · linarith only [hh, he', hδ, h₂, hμ]

theorem shiftIn_bound (j : t.Node) : |t.shiftIn M u j| ≤ t.allowance M u := by
  have hu : (u : ℝ) ≠ 0 := by exact_mod_cast g.hu.ne'
  by_cases hz : (t.step j).shared = .Z
  · simpa [shiftIn, hz] using t.allowance_nonneg M u
  have h := g.volume_error j
  have he : (t.axis u j : ℝ) / u = 1 + 1 / (u : ℝ) := by
    rw [axis, ite_eq_right hz, Nat.cast_add, Nat.cast_one, add_div, div_self hu]
  rw [he] at h
  rwa [shiftIn, ite_eq_right hz]

theorem shiftOut_bound (j : t.Node) : |t.shiftOut M u j| ≤ t.allowance M u := by
  have hu : (u : ℝ) ≠ 0 := by exact_mod_cast g.hu.ne'
  by_cases hz : (t.step j).shared = .Z
  · have h := g.volume_error j
    have he : (t.axis u j : ℝ) / u = 1 - 1 / (u : ℝ) := by
      rw [axis, ite_eq_left hz, Nat.cast_sub g.hu, Nat.cast_one, sub_div, div_self hu]
    rw [he] at h
    rwa [shiftOut, ite_eq_left hz]
  simpa [shiftOut, hz] using t.allowance_nonneg M u

theorem loss_bounds (j : t.Node) : 0 ≤ t.loss M u j ∧ t.loss M u j ≤ t.allowance M u := by
  have hμ := log_succ_nonneg M
  have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) u) hμ
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) t.arity) hμ
  have hG : (0 : ℝ) < t.grid M u j := by exact_mod_cast g.grid_pos j
  unfold allowance overhead loss
  push_cast
  split
  next hz =>
    obtain ⟨hl, hu⟩ := g.output_grid hz
    have hb : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_lt_one.trans g.hM)
    have hh : (0 : ℝ) < t.h M j := by exact_mod_cast h_pos g.hd j
    have hc := log_le_log hG (Nat.cast_le.mpr hu)
    rw [Nat.cast_mul, Nat.cast_mul, Digits.B, Nat.cast_pow,
      log_mul (by positivity) (by positivity), log_mul (by positivity) hh.ne', log_pow] at hc
    norm_num at hc
    refine ⟨sub_nonneg.mpr (log_le_log hh (Nat.cast_le.mpr hl)), ?_⟩
    have he := mul_le_mul_of_nonneg_left g.log_M (Nat.cast_nonneg (α := ℝ) u)
    linarith only [hc, g.log_three, he, h₂, hμ]
  next hz =>
    obtain ⟨hl, hu⟩ := g.input_grid hz
    have hv : (0 : ℝ) < t.volume M u j := by exact_mod_cast g.volume_pos j
    have hc := log_le_log hG (Nat.cast_le.mpr hu)
    rw [Nat.cast_mul, log_mul (by positivity) hv.ne'] at hc
    norm_num at hc
    obtain ⟨hlo, hhi⟩ := g.type_error j
    refine ⟨add_nonneg (sub_nonneg.mpr (log_le_log hv (Nat.cast_le.mpr hl))) hlo, ?_⟩
    linarith only [hc, g.log_three, hhi, h₁, h₂, hμ]

end Valid
end SparseCounting.Wide.Window.Tree
