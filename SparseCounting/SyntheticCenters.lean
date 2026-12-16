import SparseCounting.IntegerRadii

/-!
# Estimating the centers by a synthetic word

A single extra list of uniform indices supplies an independent product
word at each proposed bias. We only need concentration for the branch
selected by the real sample. The centers, radii and offsets used by the
compiler are integers.
-/

open Finset
namespace SparseCounting.Expansion
variable {n m k p T A : ℕ} [hp : Fact p.Prime]

theorem synthetic_tail [NeZero m] (hn : n ≤ 2^k) (w : Bits m) {a : ℝ} (ha : 0 ≤ a) :
    let L := Layout.dyadic p T k
    chance (fun x : Fin n → Fin m ↦ ∃ j,
      16 * Real.sqrt (a + (L.plan.label k j : ℝ)) * L.plan.sigma k j <
        |L.observation hn j (w ∘ x) - center w (L.observation hn j)|) ≤
      32 * Real.exp (-8 * a) := by
  intro L
  let U (j : L.plan.Slot) := 16 * Real.sqrt (a + (L.plan.label k j : ℝ))
  let P (j : L.plan.Slot) (y : Bits n) := U j * L.plan.sigma k j <
    |L.observation hn j y - center w (L.observation hn j)|
  refine le_trans (chance_exists (fun j x ↦ P j (w ∘ x))) ?_
  calc
    _ ≤ ∑ j, (16 * Real.exp (-8*a)) * Real.exp (-8) ^ L.plan.label k j := by
      apply sum_le_sum
      intro j _
      rw [sample_event w (P j), ← product_event]
      have h := (Layout.padded_mgf (p := p) T hn 1 (fun _ ↦ bitLaw w) j).tail
        (Layout.sigma_pos T k j) (show 0 ≤ U j by unfold U; positivity)
      refine (MeasureTheory.measureReal_mono (fun y hy ↦ le_of_lt (show P j y from hy))).trans
        (h.trans ?_)
      rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      apply mul_le_mul_of_nonneg (by norm_num : (2:ℝ) ≤ 16) _ (by positivity) (by positivity)
      apply Real.exp_le_exp.mpr
      unfold U
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
      linarith [Nat.cast_nonneg (α := ℝ) (L.plan.label k j)]
    _ ≤ 16 * Real.exp (-8*a) * 2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (Layout.label_sum T k) (by positivity)
    _ = _ := by ring

/-- The same synthetic indices can be used for every possible sample count. -/
def start (L : Layout k) (hn : n ≤ 2^k) (A : ℕ) (y : Fin n → Fin m)
    (t : Fin (m+1)) (j : L.plan.Slot) :=
  L.value (padding hn 1) j (fun i ↦ decide ((y i).val < t.val)) - radius L.plan k A j

abbrev Draw (n : ℕ) :=
  (Equiv.Perm (Fin n) × (Fin (n/64) → Fin n)) × (Fin n → Fin (n/64))

theorem int_cover {u v R : ℕ} (h : |(u : ℝ) - v| ≤ R) :
    v - R ≤ u ∧ u < v - R + p ^ Nat.clog p (2*R+1) := by
  have hq := Nat.le_pow_clog hp.out.one_lt (2*R+1)
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hl : v ≤ R + u := by exact_mod_cast (show (v:ℝ) ≤ R + u by linarith)
  have hu : u ≤ R + v := by exact_mod_cast (show (u:ℝ) ≤ R + v by linarith)
  omega

theorem cover_draw (hT : 128 ≤ T) (hn : T < n) (ha : 1 ≤ A) (z : Bits n) :
    let k := Nat.clog 2 n
    let hn' : n ≤ 2^k := Nat.le_pow_clog (by decide) _
    let L := Layout.dyadic p T k
    2 * 2^A * failures (fun i : Draw n ↦ ¬ L.InWindows p (padding hn' i.1.1)
      (start L hn' (A+1) i.2 (weight (z ∘ i.1.2))) (digits p L.plan k (A+1)) z) ≤
      Fintype.card (Draw n) := by
  intro k hpad L
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero (n/64) := ⟨by omega⟩
  let a : ℝ := ↑(A+1 : ℕ)
  have ha' : 1 ≤ a := by unfold a; exact_mod_cast (show 1 ≤ A+1 by omega)
  have hu : 2^k ≤ 2*n := (root_padding (by omega : 1 < n)).le
  have ht : T < 2^k := hn.trans_le hpad
  have hk : 4 ≤ k := by
    by_contra! h
    have he : 2^k ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let t (i : Equiv.Perm (Fin n) × (Fin (n/64) → Fin n)) := weight (z ∘ i.2)
  let bad (i : Equiv.Perm (Fin n) × (Fin (n/64) → Fin n)) := ¬ ∀ j,
    |(L.value (padding hpad i.1) j z : ℝ) - L.sampleCenter hpad (t i) j| ≤
    L.plan.radius k n (A+1) j
  let extra (i) (y : Fin n → Fin (n/64)) := ∃ j,
    16 * Real.sqrt (a + (L.plan.label k j : ℝ)) * L.plan.sigma k j <
    |L.observation hpad j (sampleWord (t i) ∘ y) - L.sampleCenter hpad (t i) j|
  refine failures_pair _ bad extra ?_ ?_ ?_
  · intro i y h
    by_contra! hh
    apply h
    intro j
    apply int_cover
    have he := hh.1 j
    have hf := not_lt.mp (fun e ↦ hh.2 ⟨j,e⟩)
    have h₁ := (radius_bounds (positive_plan p T k) k (by omega : 128 ≤ n)
      (by omega : 1 ≤ A+1) j).1
    have h₂ : 16 * Real.sqrt (a + (L.plan.label k j : ℝ)) * L.plan.sigma k j ≤
        L.plan.radius k n (A+1) j := by
      unfold Plan.radius
      unfold a
      have hs := L.plan.sigma_nonneg k j
      nlinarith [mul_nonneg hs (Real.sqrt_nonneg (↑(A+1 : ℕ) + (L.plan.label k j : ℝ))),
        mul_nonneg hs (Real.sqrt_nonneg ((n : ℝ)*↑(A+1 : ℕ)/↑(n/64 : ℕ)))]
    apply le_trans (abs_sub_le _ (L.sampleCenter hpad (t i) j) _)
    rw [abs_sub_comm (L.sampleCenter hpad (t i) j)]
    exact (add_le_add he (hf.trans h₂)).trans ((two_mul _).symm.le.trans h₁)
  · apply (chance_spec _ _).mp
    have h := Layout.lemma_five (p := p) (m := n/64) hpad hu hk ht z ha'
      (by norm_num : (16:ℝ) ≤ 100)
    have hr : (↑(2 * (2 * 2^A) : ℕ) : ℝ) = 2 * 2^a := by
      unfold a
      rw [Real.rpow_natCast, pow_succ']
      push_cast
      rfl
    rw [hr]
    exact h
  · intro i
    apply (chance_spec _ _).mp
    have h := synthetic_tail (p := p) (T := T) hpad (sampleWord (t i)) (by linarith : 0 ≤ a)
    have hr : (↑(2 * (2 * 2^A) : ℕ) : ℝ) = 2 * 2^a := by
      unfold a
      rw [Real.rpow_natCast, pow_succ']
      push_cast
      rfl
    rw [hr]
    exact (mul_le_mul_of_nonneg_left (h.trans (le_add_of_nonneg_right (by positivity)))
      (by positivity)).trans (error_budget ha')

end SparseCounting.Expansion
