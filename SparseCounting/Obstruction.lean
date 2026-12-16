import SparseCounting.FiniteTests
import SparseCounting.RestrictDegree
import SparseCounting.MajorityTail

/-!
# From majority on a restriction to degree and sparsity lower bounds

The test function need only agree with majority outside a small exceptional
set in the free cube. Accuracy is pointwise before the restriction.
-/

noncomputable section
namespace SparseCounting
variable {K : Type*} [Field K] {n m b d s h : ℕ}
variable {Ω : Type*} {a : ℝ}

theorem free_cube_error {f : Bits m → K} (hf : Sparse f (h-1) s)
    (hm : 0 < m) (ha : Real.logb 2 3 ≤ a) (hu : a ≤ 3*m) (hh : 1 ≤ h)
    (hd : (h : ℝ) ≤ Real.sqrt (m*a)/256 ∨ m = 1 ∧ h = 1) :
    6/5 * (2 : ℝ)^(-a) ≤ chance (fun z ↦ f z ≠ majority K z) := by
  rcases hd with hdeg | ⟨rfl,rfl⟩
  · exact lemma_six hm ha hu hf (by omega) hdeg
  · have he := majority_errors (h := 1) hf (by decide) (by decide)
    have hx : (1 : ℝ) ≤ failures (fun z ↦ f z ≠ majority K z) := by
      exact_mod_cast (show 1 ≤ failures (fun z ↦ f z ≠ majority K z) by
        simpa [threshold] using he)
    rw [chance_fraction]
    norm_num [Bits]
    linarith [error_third ha]

theorem restriction_lower [NeZero n] {g : Bits n → K} (hg : Sparse g d s)
    (hb : m+b ≤ n) (hh : 2*h ≤ n) (hm : 0 < m) (ha : Real.logb 2 3 ≤ a)
    (hu : a ≤ 3*m) (hh0 : 1 ≤ h) (hd : (h : ℝ) ≤ Real.sqrt (m*a)/256 ∨ m = 1 ∧ h = 1)
    (hc : (if d < h then 0 else s * (2 * ((↑(m+b : ℕ) : ℝ) / n)^h)) ≤ 1/10) :
    27/25 * (2 : ℝ)^(-a) ≤ avg (fun σ : Equiv.Perm (Fin n) ↦
      chance (fun z : Bits m ↦ g (restrictBits b σ z) ≠ majority K z)) := by
  let E (σ : Equiv.Perm (Fin n)) :=
    Sparse (fun z : Bits m ↦ g (restrictBits b σ z)) (h-1) s
  have hE : 9/10 ≤ chance E := by
    have h0 : chance (fun σ ↦ ¬ E σ) ≤ 1/10 := (hg.restrict_bound hb hh).trans hc
    rw [chance_compl] at h0
    linarith
  calc
    _ = 9/10 * (6/5 * (2 : ℝ)^(-a)) := by ring
    _ ≤ chance E * (6/5 * (2 : ℝ)^(-a)) := mul_le_mul_of_nonneg_right hE (by positivity)
    _ = avg (fun σ ↦ flag (E σ) * (6/5 * (2 : ℝ)^(-a))) := (avg_mul _ _).symm
    _ ≤ _ := by
      apply avg_mono
      intro σ
      by_cases hσ : E σ
      · rw [flag_true hσ, one_mul]
        exact free_cube_error hσ hm ha hu hh0 hd
      · rw [flag_false hσ, zero_mul]
        exact chance_nonneg _

/-- If the restriction is close to majority then both a degree-h term
and at least (n/(m+b))^h / 20 terms are necessary. -/
theorem restriction_obstruction [NeZero n] (P : Ω → Bits n → K) (f : Bits n → K)
    (hp : ∀ i, Sparse (P i) d s)
    (he : TestBound (fun i x ↦ P i x ≠ f x) ((2 : ℝ)^(-a)))
    (hb : m+b ≤ n) (hh : 2*h ≤ n) (hm : 0 < m) (ha : Real.logb 2 3 ≤ a)
    (hu : a ≤ 3*m) (hh0 : 1 ≤ h) (hd : (h : ℝ) ≤ Real.sqrt (m*a)/256 ∨ m = 1 ∧ h = 1)
    (hclose : ∀ σ : Equiv.Perm (Fin n),
      chance (fun z : Bits m ↦ f (restrictBits b σ z) ≠ majority K z) ≤
        (2 : ℝ)^(-a) / 20) :
    h ≤ d ∧ ((n : ℝ) / ↑(m+b : ℕ))^h ≤ 20 * s := by
  have hx : 1/10 < (if d < h then 0 else s * (2 * ((↑(m+b : ℕ) : ℝ) / n)^h)) := by
    by_contra! hc
    let x (w : Equiv.Perm (Fin n) × Bits m) := restrictBits b w.1 w.2
    have he' : 103/100 * (2 : ℝ)^(-a) ≤ (2 : ℝ)^(-a) := by
      apply he _ x
      intro i
      let R (σ : Equiv.Perm (Fin n)) (z : Bits m) :=
        P i (restrictBits b σ z) ≠ f (restrictBits b σ z)
      rw [chance_product R]
      have hl := restriction_lower (hp i) hb hh hm ha hu hh0 hd hc
      have hu' (σ : Equiv.Perm (Fin n)) :
          chance (fun z : Bits m ↦ P i (restrictBits b σ z) ≠ majority K z) ≤
            chance (R σ) + (2 : ℝ)^(-a)/20 := by
        refine le_trans (chance_mono ?_) ((chance_union (R σ) _).trans
          (add_le_add le_rfl (hclose σ)))
        exact fun z hz ↦ or_iff_not_imp_left.mpr fun h1 h2 ↦ hz ((not_not.mp h1).trans h2)
      have h' := hl.trans (avg_mono hu')
      rw [avg_add, avg_const] at h'
      linarith
    linarith [show 0 < (2 : ℝ)^(-a) by positivity]
  split at hx
  · norm_num at hx
  · rename_i hn
    refine ⟨le_of_not_gt hn, ?_⟩
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have hm' : 0 < (↑(m+b : ℕ) : ℝ) := by positivity
    rw [div_pow, div_le_iff₀ (by positivity)]
    rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, lt_div_iff₀ (by positivity)] at hx
    linarith

end SparseCounting
