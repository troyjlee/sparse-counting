import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.BigOperators

/-!
# From a joint count predictor to a low-rank matrix

A realization consists of multilinear terms tagged by the output indicator they
contribute to. Its size counts the terms across all indicators together.
-/

open Finset Matrix

namespace SparseCounting

variable {n : ℕ} {K : Type*} [Field K]

abbrev Bits (n : ℕ) := Fin n → Bool

def weight (z : Bits n) : Fin (n + 1) :=
  ⟨(univ.filter fun i ↦ z i = true).card, Nat.lt_succ_of_le (by
    simpa using Finset.card_le_univ (univ.filter fun i ↦ z i = true))⟩

def bit (K : Type*) [Field K] (x : Bool) : K := if x then 1 else 0

theorem bit_and (a b : Bool) : bit K (a && b) = bit K a * bit K b := by
  cases a <;> cases b <;> simp [bit]

structure Table (n : ℕ) (K : Type*) where
  size : ℕ
  label : Fin size → Fin (n + 1)
  coeff : Fin size → K
  vars : Fin size → Finset (Fin n)

namespace Table

def term (P : Table n K) (z : Bits n) (t : Fin P.size) : K :=
  P.coeff t * ∏ i ∈ P.vars t, bit K (z i)

def eval (P : Table n K) (z : Bits n) (j : Fin (n + 1)) : K :=
  ∑ t, if P.label t = j then P.term z t else 0

def Correct (P : Table n K) (z : Bits n) : Prop :=
  ∀ j, P.eval z j = if j = weight z then 1 else 0

def read (P : Table n K) (f : Fin (n + 1) → K) (z : Bits n) : K :=
  ∑ j, f j * P.eval z j

theorem read_correct (P : Table n K) (f : Fin (n + 1) → K) {z : Bits n}
    (h : P.Correct z) : P.read f z = f (weight z) := by
  unfold Correct at h
  simp [read, h, mul_ite]

theorem read_eq_sum (P : Table n K) (f : Fin (n + 1) → K) (z : Bits n) :
    P.read f z = ∑ t, f (P.label t) * P.term z t := by
  unfold read eval
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

variable {α β : Type*} [Fintype β]

def onAnd (P : Table n K) (f : Fin (n + 1) → K) (x : α → Bits n) (y : β → Bits n) :
    Matrix α β K := Matrix.of fun a b ↦ P.read f (fun i ↦ x a i && y b i)

/-- Substitution on the intersection costs at most one rank per term. -/
theorem rank_onAnd_le (P : Table n K) (f : Fin (n + 1) → K)
    (x : α → Bits n) (y : β → Bits n) : (P.onAnd f x y).rank ≤ P.size := by
  let U : Matrix α (Fin P.size) K := Matrix.of fun a t ↦
    f (P.label t) * P.term (x a) t
  let V : Matrix (Fin P.size) β K := Matrix.of fun t b ↦ ∏ i ∈ P.vars t, bit K (y b i)
  have factor : P.onAnd f x y = U * V := by
    ext a b
    simp only [onAnd, Matrix.of_apply, read_eq_sum, Matrix.mul_apply, U, V, term, bit_and,
      Finset.prod_mul_distrib, mul_assoc]
  rw [factor]
  exact (Matrix.rank_mul_le_left U V).trans (by simpa using U.rank_le_card_width)

end Table

/-- Count failures for finite uniform randomness. -/
noncomputable def failures {Ω : Type*} [Fintype Ω] (bad : Ω → Prop) : ℕ := by
  classical
  exact (univ.filter bad).card

open scoped Classical in
theorem failures_eq {α : Type*} [Fintype α] (P : α → Prop) :
    failures P = ∑ a, if P a then 1 else 0 := by
  simp [failures, Finset.sum_boole]

theorem fixing {Ω δ : Type*} [Fintype Ω] [Nonempty Ω] [Fintype δ]
    (bad : Ω → δ → Prop) (D : ℕ)
    (h : ∀ z, D * failures (fun ω ↦ bad ω z) ≤ Fintype.card Ω) :
    ∃ ω, D * failures (bad ω) ≤ Fintype.card δ := by
  classical
  simp_rw [failures_eq, Finset.mul_sum] at h ⊢
  by_contra! hn
  have ht := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun ω _ ↦ hn ω)
  have hu := Finset.sum_le_sum (s := univ) (fun z _ ↦ h z)
  rw [Finset.sum_comm] at hu
  simp only [Finset.sum_const, card_univ, smul_eq_mul] at ht hu
  exact (not_lt_of_ge (hu.trans_eq (Nat.mul_comm _ _))) ht

/-- A simultaneous pointwise predictor gives a deterministic approximation to
any function of intersection size. D is the reciprocal error, e.g. 2^A. -/
theorem count_to_matrix {Ω α β : Type*} [Fintype Ω] [Nonempty Ω] [Fintype α] [Fintype β]
    (P : Ω → Table n K) (s D : ℕ) (hs : ∀ ω, (P ω).size ≤ s)
    (hp : ∀ z, D * failures (fun ω ↦ ¬ (P ω).Correct z) ≤ Fintype.card Ω)
    (f : Fin (n + 1) → K) (x : α → Bits n) (y : β → Bits n) :
    ∃ M : Matrix α β K, M.rank ≤ s ∧
      D * failures (fun ab : α × β ↦
        M ab.1 ab.2 ≠ f (weight (fun i ↦ x ab.1 i && y ab.2 i))) ≤
        Fintype.card (α × β) := by
  classical
  let z (ab : α × β) : Bits n := fun i ↦ x ab.1 i && y ab.2 i
  obtain ⟨ω, hω⟩ := fixing (fun ω ab ↦ ¬ (P ω).Correct (z ab)) D (fun ab ↦ hp (z ab))
  refine ⟨(P ω).onAnd f x y, ((P ω).rank_onAnd_le f x y).trans (hs ω), ?_⟩
  apply le_trans _ hω
  apply Nat.mul_le_mul_left
  unfold failures
  apply Finset.card_le_card
  intro ab hab
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
  exact fun hz ↦ hab ((P ω).read_correct f hz)

end SparseCounting
