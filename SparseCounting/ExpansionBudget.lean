import SparseCounting.WindowRun
import SparseCounting.CountBound

/-!
# A common bound for sparsity and work

The width grows exponentially in the degree allowance. A fixed power
also pays for the quadratic dictionary scans, loops over empty tuples,
the input wires, integer centers, sample substitution, and random draws.
-/

namespace SparseCounting.Expansion
open Finset

variable {w k n m : ℕ}

theorem tree_budget (hw : 4 ≤ w) (hk : 2^k ≤ w) : treeSize k ≤ w^3 := by
  have h : k ≤ w := (Nat.lt_two_pow_self (n := k)).le.trans hk
  calc
    _ ≤ w * (3 + 2*w) := by unfold treeSize; gcongr
    _ ≤ w * w^2 := Nat.mul_le_mul_left _ (by nlinarith)
    _ = w^3 := by ring

theorem window_budget (hw : 4 ≤ w) (hk : 2^k ≤ w) :
    windowBudget k w ≤ w^24 := by
  have hk' : k ≤ w := (Nat.lt_two_pow_self (n := k)).le.trans hk
  have hs : 2*k+1 ≤ w^2 := by nlinarith
  have ht := tree_budget hw hk
  have hp : 0 < w := by omega
  have bump (a : ℕ) : w^a + 1 ≤ w^(a+1) := by
    have h : 0 < w^a := Nat.pow_pos hp
    rw [pow_succ]
    nlinarith
  have hx : w + w * (2*w) + 1 ≤ w^3 := by
    nlinarith [Nat.mul_le_mul_right (w^2) hw]
  have hgate : gateBudget w ≤ w^14 := by
    unfold gateBudget joinCost
    calc
      _ ≤ w^2 * (w^3 * w^3)^2 := by gcongr; nlinarith
      _ = w^14 := by ring
  have h1 : (2*k+1) * (treeSize k * gateBudget w) ≤ w^19 := by
    calc
      _ ≤ w^2 * (w^3 * w^14) := by gcongr
      _ = w^19 := by ring
  have h2 : emitCost k (2*k+1) ((2*k+1)*w) w w ≤ w^13 := by
    have he : (2*k+1)*w ≤ w^3 := (Nat.mul_le_mul_right _ hs).trans_eq (by ring)
    have hu : w+w+1 ≤ w^2 := by nlinarith
    unfold emitCost
    calc
      _ ≤ w^4 * w^3 * w^4 * w^2 := by
        apply Nat.mul_le_mul _ hu
        exact Nat.mul_le_mul (Nat.mul_le_mul ((Nat.add_le_add_right ht 1).trans (bump 3))
          ((Nat.add_le_add_right hs 1).trans (bump 2))) ((Nat.add_le_add_right he 1).trans (bump 3))
      _ = w^13 := by ring
  refine (Nat.add_le_add h1 h2).trans ?_
  calc
    _ ≤ w^19 + w^19 := Nat.add_le_add_left (Nat.pow_le_pow_right hp (by decide)) _
    _ ≤ w^20 := by
      rw [show 20 = 19+1 from rfl, pow_succ w 19, ← Nat.mul_two]
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ w^24 := Nat.pow_le_pow_right hp (by decide)

def mergeCost (n inputs outputs : ℕ) := (2*n+1) * (inputs+outputs+1)

def frameCost (n : ℕ) := 3 * (n * (3*n+2))

/-- The inner table is computed once, even if many outer branches use it. -/
theorem frame_budget (hw : 4 ≤ w) (hn : n+1 ≤ w) {u v : ℕ} (hu : u ≤ w) (hv : v ≤ w)
    {inner scans : ℕ} (hi : inner ≤ w^16) (hs : scans ≤ (n+1)*w^24) :
    frameCost n + inner + scans + mergeCost n u v ≤ w^32 := by
  have hp : 0 < w := by omega
  have h1 : frameCost n ≤ w^4 := by
    have h : 3*n+2 ≤ w^2 := by nlinarith
    calc
      _ ≤ w * (w * w^2) := by unfold frameCost; gcongr <;> omega
      _ = _ := by ring
  have h2 : mergeCost n u v ≤ w^4 := by
    calc
      _ ≤ w^2 * w^2 := by unfold mergeCost; gcongr <;> nlinarith
      _ = _ := by ring
  have h3 : scans ≤ w^25 := hs.trans ((Nat.mul_le_mul_right _ hn).trans_eq (by ring))
  have ha : w^4 ≤ w^25 := Nat.pow_le_pow_right hp (by decide)
  have hb : w^16 ≤ w^25 := Nat.pow_le_pow_right hp (by decide)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h1.trans ha) (hi.trans hb)) h3)
    (h2.trans ha)).trans ?_
  calc
    _ = 4 * w^25 := by ring
    _ ≤ w * w^25 := Nat.mul_le_mul_right _ hw
    _ = w^26 := by ring
    _ ≤ w^32 := Nat.pow_le_pow_right hp (by decide)

noncomputable def localDegree (p : ℕ) := 2 * (4 * p * (104 * radiusConstant p))
noncomputable def degree (p T n A : ℕ) :=
  (T + 2 * localDegree p) * Nat.sqrt (n*A)

variable {A T p : ℕ}

theorem width_space (hT : 128 ≤ T) (hn : 0 < n) (ha : 1 ≤ A) :
    let w := width T (degree p T n A)
    4 ≤ w ∧ n+1 ≤ w ∧ 2 ^ Nat.clog 2 n ≤ w := by
  intro w
  let x := Nat.sqrt (n*A)
  have hx : 0 < x := Nat.sqrt_pos.mpr (Nat.mul_pos hn ha)
  have he : 2^(1+2*x) ≤ w := by
    refine (Nat.pow_le_pow_right (by decide) ?_).trans (width_ge T _)
    change 1+2*x ≤ (T+2*localDegree p)*x
    nlinarith [Nat.mul_le_mul_right x (show 3 ≤ T+2*localDegree p by omega)]
  have hh : 2*n ≤ w := by
    have h : n ≤ (x+1)^2 := (Nat.le_mul_of_pos_right n ha).trans (Nat.lt_succ_sqrt' _).le
    have h' : x+1 ≤ 2^x := Nat.lt_two_pow_self
    refine le_trans ?_ he
    rw [pow_add, pow_one, Nat.mul_comm 2 x, pow_mul]
    exact Nat.mul_le_mul_left _ (h.trans (Nat.pow_le_pow_left h' 2))
  have h4 : 4 ≤ w := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 2 ≤ 1+2*x)).trans he
  refine ⟨h4, by omega, ?_⟩
  by_cases h : n = 1
  · simpa [h] using (show 1 ≤ w by omega)
  · exact (root_padding (by omega)).le.trans hh

theorem base_degree (hT : 128 ≤ T) (hn : 0 < n) (ha : 1 ≤ A) (h : n ≤ T ∨ n ≤ A) :
    n ≤ degree p T n A := by
  unfold degree
  have h1 : 0 < Nat.sqrt (n*A) := Nat.sqrt_pos.mpr (Nat.mul_pos hn ha)
  rcases h with h|h
  · exact (show n ≤ T + 2*localDegree p by omega).trans (Nat.le_mul_of_pos_right _ h1)
  · have he := Nat.le_sqrt.mpr (Nat.mul_le_mul_left n h)
    exact he.trans (Nat.le_mul_of_pos_left _ (by omega))

theorem step_degrees (p T n : ℕ) (ha : 1 ≤ A) :
    let d := degree p T (n/64) (A+1)
    let D := degree p T n A
    d + localDegree p * Nat.sqrt (n*A) ≤ D ∧ 2*d ≤ D := by
  have h := sample_shrink n ha
  dsimp only [degree]
  exact ⟨step_cost h T _, by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ h⟩

theorem width_add (T a b : ℕ) : width T a * width T b = width T (a+b) := by
  rw [width, width, width, ← pow_add, Nat.mul_add]

end SparseCounting.Expansion
