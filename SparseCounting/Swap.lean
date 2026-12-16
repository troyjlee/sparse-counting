import SparseCounting.BitLaw

/-!
# One step of sampling without replacement

Swap a fresh position with each position outside the existing constraints.
Averaging the number of successful swaps in two ways gives an exact identity.
-/

noncomputable section
open Finset

namespace SparseCounting

variable {n : ℕ}

def agrees (S : Finset (Fin n)) (y x : Bits n) : Prop :=
  ∀ i ∈ S, x i = y i

def permMass (z : Bits n) (S : Finset (Fin n)) (y : Bits n) : ℝ :=
  chance (fun σ : Equiv.Perm (Fin n) ↦ agrees S y (z ∘ σ))

theorem swap_agrees (z y : Bits n) {S : Finset (Fin n)} {i j : Fin n}
    (hi : i ∉ S) (hj : j ∉ S) (σ : Equiv.Perm (Fin n)) :
    agrees (insert i S) y (z ∘ (σ * Equiv.swap i j : Equiv.Perm (Fin n))) ↔
      agrees S y (z ∘ σ) ∧ z (σ j) = y i := by
  have he (r) (hr : r ∈ S) : Equiv.swap i j r = r :=
    Equiv.swap_apply_of_ne_of_ne (fun e ↦ hi (e ▸ hr)) (fun e ↦ hj (e ▸ hr))
  constructor
  · intro h
    constructor
    · intro r hr
      simpa only [Function.comp_apply, Equiv.Perm.mul_apply, he r hr] using
        h r (mem_insert_of_mem hr)
    · simpa using h i (mem_insert_self _ _)
  · rintro ⟨h, hx⟩ r hr
    rcases mem_insert.mp hr with rfl | hr
    · simpa using hx
    · simpa only [Function.comp_apply, Equiv.Perm.mul_apply, he r hr] using h r hr

variable [NeZero n]

theorem swap_count (z y : Bits n) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ S) (σ : Equiv.Perm (Fin n)) :
    (∑ j ∈ Sᶜ, flag (agrees (insert i S) y (z ∘ (σ * Equiv.swap i j : Equiv.Perm (Fin n))))) =
      flag (agrees S y (z ∘ σ)) * (n * freq z (y i) - tally S y (y i)) := by
  by_cases h : agrees S y (z ∘ σ)
  · rw [flag_true h, one_mul]
    have ht : tally S (z ∘ σ) (y i) = tally S y (y i) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [h j hj]
    have hall : tally univ (z ∘ σ) (y i) = n * freq z (y i) := by
      rw [← tally_univ]
      exact Equiv.sum_comp σ (fun j ↦ flag (z j = y i))
    rw [← ht, ← hall, eq_sub_iff_add_eq, add_comm]
    refine Eq.trans ?_ (sum_add_sum_compl S (fun j ↦ flag ((z ∘ σ) j = y i)))
    congr 1
    refine sum_congr rfl (fun j hj ↦ ?_)
    exact congrArg flag (propext ((swap_agrees z y hi (mem_compl.mp hj) σ).trans (and_iff_right h)))
  · rw [flag_false h, zero_mul]
    exact sum_eq_zero fun j hj ↦ flag_false fun ha ↦
      h ((swap_agrees z y hi (mem_compl.mp hj) σ).mp ha).1

theorem permMass_insert (z y : Bits n) {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    permMass z (insert i S) y * ((n : ℝ) - S.card) =
      permMass z S y * (n * freq z (y i) - tally S y (y i)) := by
  let f (σ : Equiv.Perm (Fin n)) := flag (agrees (insert i S) y (z ∘ σ))
  have hs : (S.card : ℝ) ≤ n := by
    exact_mod_cast (show S.card ≤ n by simpa using card_le_univ S)
  have he : (↑Sᶜ.card : ℝ) = n - (S.card : ℝ) := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (by exact_mod_cast hs)]
  have h := congrArg (avg (Ω := Equiv.Perm (Fin n))) (funext (swap_count z y hi))
  rw [avg_mul] at h
  let g (j : Fin n) := f ∘ (Equiv.mulRight (Equiv.swap i j))
  change avg (fun σ ↦ ∑ j ∈ Sᶜ, g j σ) = _ at h
  rw [avg_sum Sᶜ g] at h
  unfold g at h
  simp only [avg_equiv, sum_const, nsmul_eq_mul, he] at h
  rw [mul_comm]
  exact h

end SparseCounting
