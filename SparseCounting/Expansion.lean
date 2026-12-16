import SparseCounting.Selections
import SparseCounting.Sparse
import Mathlib.Algebra.Field.ZMod

/-!
# Expanding one coefficient

The index set for a coefficient is independent of the Boolean input. Its members
are selections with a prescribed weighted sum and individual orders less than p.
-/

open Finset Polynomial

namespace SparseCounting

variable {p n : ℕ} [hp : Fact p.Prime]

/-- The successive binomial polynomials require divisions only by units. -/
theorem choose_step (v k : ℕ) (hk : k + 1 < p) :
    (v.choose k : ZMod p) * ((v : ZMod p) + -(k : ZMod p)) * (↑(k + 1 : ℕ))⁻¹ =
      (v.choose (k + 1) : ZMod p) := by
  have hu : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro he
    have h := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt hk, ZMod.val_zero] at h
    omega
  by_cases h : k ≤ v
  · rw [← sub_eq_add_neg, ← Nat.cast_sub h, ← Nat.cast_mul, ← Nat.choose_succ_right_eq,
      Nat.cast_mul, mul_inv_cancel_right₀ hu]
  · rw [Nat.choose_eq_zero_of_lt (by omega : v < k),
      Nat.choose_eq_zero_of_lt (by omega : v < k + 1)]
    simp

/-- At order ℓ we multiply ℓ affine shifts. Each shift adds at most one term. -/
theorem sparse_choose (v : Bits n → ℕ) {d b : ℕ}
    (hv : Sparse (fun z ↦ (v z : ZMod p)) d (2 ^ b)) (ℓ : ℕ) (hℓ : ℓ < p) :
    Sparse (fun z ↦ ((v z).choose ℓ : ZMod p)) (d * ℓ) (2 ^ ((b + 1) * ℓ)) := by
  induction ℓ with
  | zero => simpa using (Sparse.const (n := n) (1 : ZMod p))
  | succ k ih =>
    have ha := hv.add ((Sparse.const (n := n) (-(k : ZMod p))).mono (Nat.zero_le d) le_rfl)
    have hb : 2 ^ b + 1 ≤ 2 ^ (b + 1) := by
      rw [pow_succ, Nat.mul_two]
      exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _
    have h := ((ih (by omega)).mul (ha.mono le_rfl hb)).mul
      (Sparse.const (((k + 1 : ℕ) : ZMod p)⁻¹))
    rw [Nat.add_zero, Nat.mul_one, ← pow_add, ← Nat.mul_succ, ← Nat.mul_succ] at h
    exact h.congr (fun z ↦ choose_step (v z) k hℓ)

theorem expand_factor (e v : ℕ) (hv : v < p) :
    (1 + X ^ e : (ZMod p)[X]) ^ v =
      ∑ ℓ ∈ range p, X ^ (e * ℓ) * (v.choose ℓ : (ZMod p)[X]) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, ← pow_mul]
  refine Finset.sum_subset (range_mono hv) ?_
  intro ℓ _ hℓ
  rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hℓ; omega), Nat.cast_zero, mul_zero]

variable {ι : Type*} [Fintype ι]

open scoped Classical in
noncomputable def profiles (p w : ℕ) (e : ι → ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι ↦ range p).filter fun ℓ ↦ ∑ i, e i * ℓ i = w

omit hp in
theorem mem_profiles {w : ℕ} {e ℓ : ι → ℕ} :
    ℓ ∈ profiles p w e ↔ (∀ i, ℓ i < p) ∧ ∑ i, e i * ℓ i = w := by
  classical
  simp [profiles, Fintype.mem_piFinset]

theorem expand_coeff (w : ℕ) (e v : ι → ℕ) (hv : ∀ i, v i < p) :
    (∏ i, (1 + X ^ e i : (ZMod p)[X]) ^ v i).coeff w =
      ∑ ℓ ∈ profiles p w e, ∏ i, ((v i).choose (ℓ i) : ZMod p) := by
  classical
  simp_rw [fun i ↦ expand_factor (e i) (v i) (hv i)]
  rw [Finset.prod_univ_sum (κ := fun _ ↦ ℕ) (fun _ : ι ↦ range p)
    (fun i ℓ ↦ X ^ (e i * ℓ) * ((v i).choose ℓ : (ZMod p)[X])), finsetSum_coeff,
    profiles, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod,
    coeff_mul_natCast, coeff_X_pow, Nat.cast_prod]
  split_ifs with h <;> simp_all [eq_comm]

/-- A superadditive budget pays for a product with repetitions. -/
theorem weighted_budget (B : ℕ → ℕ) (hB : ∀ a b, B a + B b ≤ B (a + b))
    (d ℓ : ι → ℕ) {w : ℕ} (h : ∑ i, d i * ℓ i ≤ w) :
    ∑ i, B (d i) * ℓ i ≤ B w := by
  classical
  have repeat_le (a r : ℕ) : B a * r ≤ B (a * r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Nat.mul_succ]
      exact (Nat.add_le_add_right ih _).trans (hB _ _)
  have sum_le (S : Finset ι) : (∑ i ∈ S, B (d i) * ℓ i) ≤ B (∑ i ∈ S, d i * ℓ i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact (Nat.add_le_add (repeat_le _ _) ih).trans (hB _ _)
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h
  rw [ha]
  exact (sum_le univ).trans ((Nat.le_add_right _ _).trans (hB _ a))

/-- A single selection at total order w has degree at most w. Its log-size
exceeds the previous budget by at most the number of selected factors. -/
theorem sparse_profile (B : ℕ → ℕ) (hB : ∀ a b, B a + B b ≤ B (a + b))
    (v : ι → Bits n → ℕ) (d e : ι → ℕ)
    (hs : ∀ i, Sparse (fun z ↦ (v i z : ZMod p)) (d i) (2 ^ B (d i)))
    {M w : ℕ} (hM : 0 < M) (hd : ∀ i, d i ≤ e i) (he : ∀ i, M ≤ e i)
    (ℓ : ι → ℕ) (hℓ : ℓ ∈ profiles p w e) :
    Sparse (fun z ↦ ∏ i, ((v i z).choose (ℓ i) : ZMod p)) w (2 ^ (B w + w / M)) := by
  obtain ⟨hlt, hw⟩ := mem_profiles.mp hℓ
  obtain ⟨hdeg, hnum⟩ := selection_bounds d e ℓ M w hM hd he hw
  have ht := Sparse.prod univ (fun i z ↦ ((v i z).choose (ℓ i) : ZMod p))
    (fun i ↦ d i * ℓ i) (fun i ↦ 2 ^ ((B (d i) + 1) * ℓ i))
    (fun i _ ↦ sparse_choose (v i) (hs i) (ℓ i) (hlt i))
  refine ht.mono hdeg ?_
  rw [Finset.prod_pow_eq_pow_sum]
  apply Nat.pow_le_pow_right (by decide)
  simp only [Nat.add_mul, Nat.one_mul, Finset.sum_add_distrib]
  exact Nat.add_le_add (weighted_budget B hB d ℓ hdeg) hnum

/-- Coefficient extraction with degree and term bounds, including the cost
of adding together all admissible selections. -/
theorem sparse_coeff (B : ℕ → ℕ) (hB : ∀ a b, B a + B b ≤ B (a + b))
    (v : ι → Bits n → ℕ) (d e : ι → ℕ) (hv : ∀ i z, v i z < p)
    (hs : ∀ i, Sparse (fun z ↦ (v i z : ZMod p)) (d i) (2 ^ B (d i)))
    (M w c : ℕ) (hM : 0 < M) (hd : ∀ i, d i ≤ e i) (he : ∀ i, M ≤ e i)
    (hc : Fintype.card ι + 1 ≤ 2 ^ c) :
    Sparse (fun z ↦ (∏ i, (1 + X ^ e i : (ZMod p)[X]) ^ v i z).coeff w)
      w (2 ^ (B w + (c + 1) * (w / M))) := by
  have ht := Sparse.sum (profiles p w e)
    (fun ℓ z ↦ ∏ i, ((v i z).choose (ℓ i) : ZMod p))
    (sparse_profile B hB v d e hs hM hd he)
  have hc' := selection_count e M w hM he (profiles p w e)
    (fun _ h ↦ (mem_profiles.mp h).2)
  refine (ht.congr (fun z ↦ (expand_coeff w e (fun i ↦ v i z) (fun i ↦ hv i z)).symm)).mono
    le_rfl ?_
  apply le_trans (Nat.mul_le_mul_right _ (hc'.trans (Nat.pow_le_pow_left hc (w / M))))
  rw [← pow_mul, ← pow_add, Nat.add_mul, Nat.one_mul, Nat.add_left_comm]

end SparseCounting
