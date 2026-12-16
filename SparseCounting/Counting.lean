import SparseCounting.Sampling
import Mathlib.Data.Nat.Sqrt

/-!
# Reduction of the counting theorem to a window estimate

The remaining probabilistic hypothesis concerns integer-valued random variables
only. It has no predictors, polynomials or sparsity assumptions.
-/

open Finset

namespace SparseCounting

variable {n p T C A : ℕ} [hp : Fact p.Prime]

/-- A finite uniform predictor with a shared degree and log-size parameter d.
E is the reciprocal of the permitted pointwise error. -/
def Predicts (p T n E d : ℕ) [Fact p.Prime] : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Table n (ZMod p)),
    (∀ i, (P i).size ≤ 2 ^ ((Nat.log 2 T + 4101) * d)) ∧
    (∀ i, (P i).DegreeLE d) ∧
    ∀ z, E * failures (fun i ↦ ¬ (P i).Correct z) ≤ Fintype.card Ω

/-- One finite draw fixes the input permutation, the sample positions and
all sample-count branches. Only the true branch has a coverage requirement.
The cost bound, on the other hand, must hold for every branch. -/
def WindowsAt (p T C n A : ℕ) [Fact p.Prime] : Prop :=
  ∃ (k : ℕ) (hn : n ≤ 2 ^ k) (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (σ : Ω → Equiv.Perm (Fin n)) (x : Ω → Fin (n / 64) → Fin n)
      (a r : Ω → Fin (n / 64 + 1) → (Layout.dyadic p T k).plan.Slot → ℕ),
    (∀ i t, Layout.readCost p (r i t) ≤ C * Nat.sqrt (n * A)) ∧
    ∀ z, 2 * 2 ^ A * failures (fun i ↦
      ¬ (Layout.dyadic p T k).InWindows p (padding hn (σ i))
        (a i (weight (z ∘ x i))) (r i (weight (z ∘ x i))) z) ≤ Fintype.card Ω

theorem Predicts.mono {d e E : ℕ} (h : Predicts p T n E d) (hde : d ≤ e) :
    Predicts p T n E e := by
  obtain ⟨Ω, fi, ne, P, hs, hd, he⟩ := h
  exact ⟨Ω, fi, ne, P, fun i ↦ (hs i).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hde)),
    fun i j ↦ (hd i j).trans hde, he⟩

/-- Interpolation on the cube gives a deterministic base case, also for n = 0. -/
theorem exact_base (T n E : ℕ) : Predicts p T n E n := by
  let f (z : Bits n) (i : Fin n) : Fin 2 := if z i then 1 else 0
  let out (a : Fin n → Fin 2) := weight (fun i ↦ decide (a i = 1))
  have hs (i : Fin n) (t : Fin 2) :
      Sparse (fun z ↦ if f z i = t then (1 : ZMod p) else 0) 1 2 := by
    have hv := Sparse.coord (K := ZMod p) i
    by_cases ht : t = 1
    · refine (hv.mono le_rfl (by decide : 1 ≤ 2)).congr ?_
      intro z
      cases h : z i <;> simp [f, bit, ht, h]
    · have ht' : t = 0 := by omega
      have h := (hv.mul (Sparse.const (-1 : ZMod p))).add
        ((Sparse.const (1 : ZMod p)).mono (by decide : 0 ≤ 1 + 0) le_rfl)
      refine h.congr ?_
      intro z
      cases he : z i <;> simp [f, bit, ht', he]
  obtain ⟨P, hsize, hd, he⟩ := Table.lookup (q := fun _ : Fin n ↦ 2) (b := 1) f out hs
  have hdeg : (∑ _i : Fin n, (2 - 1 : ℕ)) = n := by simp
  rw [hdeg] at hsize hd
  have hc (z) : P.Correct z := by
    have hh : out (f z) = weight z := by
      apply congrArg weight
      funext i
      cases h : z i <;> simp [f, h]
    intro j
    simp only [he, hh, eq_comm (a := weight z)]
  refine ⟨Unit, inferInstance, inferInstance, fun _ ↦ P, fun _ ↦ hsize.trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))), fun _ ↦ hd, ?_⟩
  intro z
  simp [failures, hc]

theorem WindowsAt.step (hw : WindowsAt p T C n A) (hT : 2 ≤ T) {d : ℕ}
    (ih : Predicts p T (n / 64) (2 ^ (A + 1)) d) :
    Predicts p T n (2 ^ A) (d + C * Nat.sqrt (n * A)) := by
  obtain ⟨k, hn, Ω, fi, no, σ, x, a, r, hD, he⟩ := hw
  obtain ⟨Δ, fj, nj, P, hs, hd, hi⟩ := ih
  rw [pow_succ'] at hi
  obtain ⟨R, hsize, hdeg, hh⟩ := Layout.sample_distribution hT hn σ x a r P hs hd hD he hi
  refine ⟨Ω × Δ, inferInstance, inferInstance, R, ?_, hdeg, hh⟩
  intro i
  rw [Nat.mul_add, pow_add]
  exact hsize i

omit hp in
theorem sample_shrink (n : ℕ) (ha : 1 ≤ A) :
    2 * Nat.sqrt (n / 64 * (A + 1)) ≤ Nat.sqrt (n * A) := by
  apply Nat.le_sqrt.mpr
  let y := Nat.sqrt (n / 64 * (A + 1))
  calc
    _ = 4 * (y * y) := by change 2 * y * (2 * y) = _; ring
    _ ≤ 4 * (n / 64 * (A + 1)) := Nat.mul_le_mul_left 4 (Nat.sqrt_le _)
    _ = n / 64 * (4 * (A + 1)) := by ring
    _ ≤ n / 64 * (64 * A) := Nat.mul_le_mul_left _ (by omega)
    _ = (n / 64 * 64) * A := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

omit hp in
theorem step_cost {x y : ℕ} (h : 2 * y ≤ x) (T C : ℕ) :
    (T + 2 * C) * y + C * x ≤ (T + 2 * C) * x := by
  calc
    _ = T * y + C * (2 * y) + C * x := by ring
    _ ≤ T * x + C * x + C * x :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
        (Nat.mul_le_mul_left C h)) _
    _ = _ := by ring

/-- The counting theorem for integral accuracy, conditional only on the
existence of the finite window distributions. The constants are explicit. -/
theorem count_of_windows (hT : 2 ≤ T)
    (hw : ∀ n A, T < n → 1 ≤ A → A < n → WindowsAt p T C n A)
    (n A : ℕ) (ha : 1 ≤ A) :
    Predicts p T n (2 ^ A) ((T + 2 * C) * Nat.sqrt (n * A)) := by
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases h : n ≤ T ∨ n ≤ A
    · refine (exact_base T n (2 ^ A)).mono ?_
      by_cases hn : n = 0
      · simp [hn]
      have hs : 1 ≤ Nat.sqrt (n * A) :=
        Nat.sqrt_pos.mpr (Nat.mul_pos (Nat.pos_of_ne_zero hn) ha)
      rcases h with h | h
      · exact (h.trans (Nat.le_add_right T _)).trans (Nat.le_mul_of_pos_right _ hs)
      · have he : n ≤ Nat.sqrt (n * A) := Nat.le_sqrt.mpr (Nat.mul_le_mul_left _ h)
        exact he.trans (Nat.le_mul_of_pos_left _ (by omega))
    · have hy := ih (n / 64) (by omega) (A + 1) (by omega)
      exact ((hw n A (by omega) ha (by omega)).step hT hy).mono
        (step_cost (sample_shrink n ha) T C)

/-- Specialize the rank transfer to our joint indicator predictor. -/
theorem Predicts.to_matrix {d E : ℕ} (h : Predicts p T n E d)
    {α β : Type*} [Fintype α] [Fintype β]
    (f : Fin (n + 1) → ZMod p) (x : α → Bits n) (y : β → Bits n) :
    ∃ M : Matrix α β (ZMod p), M.rank ≤ 2 ^ ((Nat.log 2 T + 4101) * d) ∧
      E * failures (fun ab : α × β ↦
        M ab.1 ab.2 ≠ f (weight (fun i ↦ x ab.1 i && y ab.2 i))) ≤
        Fintype.card (α × β) := by
  obtain ⟨Ω, fi, ne, P, hs, _, he⟩ := h
  exact count_to_matrix P _ E hs he f x y

end SparseCounting
