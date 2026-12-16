import SparseCounting.WideTypeLocal

/-!
# Output dimensions and the entropy identity

Taking logarithms of physical output sizes makes the tree cancellation
exact. The area of the leaves is independent of the padding parameters.
The same identities hold for every root shape of the typed tree.
-/

noncomputable section
open Finset Real
namespace SparseCounting.Wide.Window

theorem Step.output_change (e : Step) :
    (∑ i : e.Index, (e.prob i : ℝ) * log ((e.child i).dim .Z)) - log (e.parent.dim .Z) =
      if e.shared = .Z then 0 else log e.c - e.entropy := by
  by_cases hz : e.shared = .Z
  · have he (i : e.Index) : (e.child i).dim .Z = e.parent.dim .Z := by
      rw [← hz, e.child_shared]
    simp only [he, ← sum_mul, e.prob_sum_real, one_mul, sub_self, ite_eq_left hz]
  · have hc : (0 : ℝ) < e.c := by exact_mod_cast e.c_pos
    have hp : (0 : ℝ) < e.parent.dim .Z := by exact_mod_cast (e.dim_pos .Z).1
    have he (i : e.Index) : log ((e.prob i : ℚ) : ℝ) =
        log ((e.child i).dim .Z) - (log e.c + log (e.parent.dim .Z)) := by
      have hi : (0 : ℝ) < (e.child i).dim .Z := by
        cases i with
        | none => exact_mod_cast (e.dim_pos .Z).2.2
        | some _ => exact_mod_cast (e.dim_pos .Z).2.1
      rw [Step.prob, ite_eq_right hz, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
        Rat.cast_natCast, Rat.cast_natCast, log_div hi.ne' (mul_pos hc hp).ne',
        log_mul hc.ne' hp.ne']
    simp only [ite_eq_right hz, Step.entropy, he, mul_sub, sum_sub_distrib, ← sum_mul,
      e.prob_sum_real, one_mul]
    ring

namespace Tree

variable {s : Shape} (t : Tree s)

/-- Product of the leaf areas, one factor for each occurrence. -/
def leafArea (M : ℕ) := ∏ j : t.Leaf, ((t.leafShape j).dim .Z) ^ (t.leafM M j)

/-- Multipliers on physical input axes. -/
def E (M : ℕ) := ∏ j : t.Node,
  if (t.step j).shared = .Z then 1 else (t.step j).c ^ (t.m M j)

/-- Multiplier on the contracted axis. -/
def Ez (M : ℕ) := ∏ j : t.Node,
  if (t.step j).shared = .Z then (t.step j).c ^ (t.m M j) else 1

def H (M : ℕ) := ∏ j : t.Node, t.h M j
def Q (M u : ℕ) := (s.dim .Z)^M * ∏ j : t.Node, t.grid M u j
def F (M u : ℕ) := t.leafArea M * ∏ j : t.Node,
  if (t.step j).shared = .Z then 1 else t.volume M u j
def W (M u : ℕ) := ∏ j : t.Node,
  if (t.step j).shared = .Z then t.volume M u j else 1

def I (M : ℕ) := t.Ez M ^ 2
def J (M u : ℕ) := t.W M u ^ 2

def hIn := ∑ j : t.Node,
  if (t.step j).shared = .Z then 0 else (t.reach j : ℝ) * (t.step j).entropy

def hOut := ∑ j : t.Node,
  if (t.step j).shared = .Z then (t.reach j : ℝ) * (t.step j).entropy else 0

def sideRate (u : ℕ) := log (s.dim .Z) + t.hIn / u
def widthRate (u : ℕ) := 2 * (t.score - t.hOut / u)

theorem leafArea_pos (M : ℕ) : 0 < t.leafArea M := prod_pos fun j _ ↦ pow_pos (t.leaf_pos j) _

theorem E_pos (M : ℕ) : 0 < t.E M := by
  refine prod_pos fun j _ ↦ ?_
  split
  · exact Nat.zero_lt_one
  · exact pow_pos (t.step j).c_pos _

theorem Ez_pos (M : ℕ) : 0 < t.Ez M := by
  refine prod_pos fun j _ ↦ ?_
  split
  · exact pow_pos (t.step j).c_pos _
  · exact Nat.zero_lt_one

theorem I_pos (M : ℕ) : 0 < t.I M := pow_pos (t.Ez_pos M) _

variable {t} {M u : ℕ}

private theorem log_nat_prod {ι : Type*} [Fintype ι] (f : ι → ℕ) (hf : ∀ i, 0 < f i) :
    log ((∏ i, f i : ℕ) : ℝ) = ∑ i, log (f i) := by
  rw [Nat.cast_prod, log_prod]
  exact fun i _ ↦ by exact_mod_cast (hf i).ne'

theorem log_E (M : ℕ) (t : Tree s) : log (t.E M) = ∑ j : t.Node,
    if (t.step j).shared = .Z then 0 else (t.m M j : ℝ) * log (t.step j).c := by
  rw [E, log_nat_prod]
  · refine sum_congr rfl fun j _ ↦ ?_
    split <;> simp [log_pow]
  · intro j
    split
    · exact Nat.zero_lt_one
    · exact pow_pos (t.step j).c_pos _

theorem log_Ez (M : ℕ) (t : Tree s) : log (t.Ez M) = ∑ j : t.Node,
    if (t.step j).shared = .Z then (t.m M j : ℝ) * log (t.step j).c else 0 := by
  rw [Ez, log_nat_prod]
  · refine sum_congr rfl fun j _ ↦ ?_
    split <;> simp [log_pow]
  · intro j
    split
    · exact pow_pos (t.step j).c_pos _
    · exact Nat.zero_lt_one

theorem log_leafArea (hd : t.denom ∣ M) :
    log (t.leafArea M) = M * log (s.dim .Z) +
      ∑ j : t.Node, if (t.step j).shared = .Z then 0
        else (t.m M j : ℝ) * (log (t.step j).c - (t.step j).entropy) := by
  rw [leafArea, log_nat_prod _ (fun j ↦ pow_pos (t.leaf_pos j) _)]
  have ht := t.telescope (fun a ↦ log (a.dim .Z))
  simp_rw [Step.output_change] at ht
  simp only [Nat.cast_pow, log_pow, leafM_cast hd, m_cast hd, mul_assoc, ← mul_sum]
  rw [← ht, mul_add]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  split <;> ring

namespace Valid

variable (g : t.Valid M u)
include g

theorem Q_pos : 0 < t.Q M u :=
  Nat.mul_pos (pow_pos t.root_pos _) (prod_pos fun j _ ↦ g.grid_pos j)

theorem F_pos : 0 < t.F M u := by
  refine Nat.mul_pos (t.leafArea_pos _) (prod_pos fun j _ ↦ ?_)
  split
  · exact Nat.zero_lt_one
  · exact g.volume_pos j

theorem W_pos : 0 < t.W M u := by
  refine prod_pos fun j _ ↦ ?_
  split
  · exact g.volume_pos j
  · exact Nat.zero_lt_one

theorem J_pos : 0 < t.J M u := pow_pos g.W_pos _

theorem H_pos : 0 < t.H M := prod_pos fun j _ ↦ h_pos g.hd j

theorem log_H : log (t.H M) = ∑ j : t.Node, log (t.h M j) :=
  log_nat_prod _ (h_pos g.hd)

theorem log_Q : log (t.Q M u) = M * log (s.dim .Z) +
    ∑ j : t.Node, log (t.grid M u j) := by
  have h : 0 < ∏ j : t.Node, t.grid M u j := prod_pos fun j _ ↦ g.grid_pos j
  have hr := t.root_pos
  rw [Q, Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_pow, log_pow,
    log_nat_prod _ g.grid_pos]

theorem log_F : log (t.F M u) = M * log (s.dim .Z) + ∑ j : t.Node,
    if (t.step j).shared = .Z then 0
    else (t.m M j : ℝ) * (log (t.step j).c - (t.step j).entropy) + log (t.volume M u j) := by
  have h (j : t.Node) : 0 < (if (t.step j).shared = .Z then 1 else t.volume M u j) := by
    split
    · exact Nat.zero_lt_one
    · exact g.volume_pos j
  have ha := t.leafArea_pos M
  have hp := prod_pos (s := univ) (fun j _ ↦ h j)
  rw [F, Nat.cast_mul, log_mul (by positivity) (by positivity),
    log_leafArea g.hd, log_nat_prod _ h, add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  split <;> simp

theorem log_W : log (t.W M u) = ∑ j : t.Node,
    if (t.step j).shared = .Z then log (t.volume M u j) else 0 := by
  rw [W, log_nat_prod]
  · refine sum_congr rfl fun j _ ↦ ?_
    split <;> simp
  · intro j
    split
    · exact g.volume_pos j
    · exact Nat.zero_lt_one

end Valid
end Tree
end SparseCounting.Wide.Window
