import SparseCounting.CountBound

/-!
# Integer-only window parameters

Round upward at every node. The additive unit lost at a high node is
paid for by its promotion factor, which keeps the total loss bounded.
-/

open Finset
namespace SparseCounting.Expansion

def up (a : ℕ) := Nat.sqrt a + 1

theorem up_lower (a : ℕ) : Real.sqrt a ≤ (up a : ℝ) := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by exact_mod_cast (Nat.lt_succ_sqrt' a).le⟩

theorem up_upper (a : ℕ) : (up a : ℝ) ≤ Real.sqrt a + 1 := by
  unfold up
  rw [Nat.cast_add, Nat.cast_one]
  gcongr
  apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
  exact_mod_cast Nat.sqrt_le' a

theorem up_mul (x y : ℕ) :
    Real.sqrt x * y ≤ (up (x*y^2) : ℝ) ∧
    (up (x*y^2) : ℝ) ≤ Real.sqrt x * y + 1 := by
  have e : Real.sqrt (↑(x*y^2) : ℝ) = Real.sqrt x * y := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [← e]
  exact ⟨up_lower _, up_upper _⟩

def scale : (t : Plan) → ℕ → t.Slot → ℕ
  | .leaf, k, _ => up (2^k)
  | .node K M _ t, k, (false,j) => up (K * (scale t (half k) j + M)^2)
  | .node K M _ _, _, (true,_) => up (K * (M^2)^2)

def Positive : Plan → Prop
  | .leaf => True
  | .node K _ _ t => 1 ≤ K ∧ Positive t

theorem positive_plan (p T k : ℕ) [hp : Fact p.Prime] :
    Positive (Layout.dyadic p T k).plan := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [Layout.dyadic]
    split
    next h => exact ⟨Nat.one_le_pow _ _ (by decide), ih _ (half_lt h.1)⟩
    next => trivial

theorem scale_bounds (t : Plan) (h : Positive t) (k : ℕ) (j : t.Slot) :
    t.sigma k j ≤ scale t k j ∧ (scale t k j : ℝ) ≤ 2 * t.sigma k j := by
  induction t generalizing k with
  | leaf =>
    have h₁ := up_lower (2^k)
    have h₂ := up_upper (2^k)
    have h₃ : (1 : ℝ) ≤ Real.sqrt ((2^k : ℕ) : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_pow k 2 (by decide))
    simp only [Plan.sigma, rootSize, scale, Nat.cast_pow, Nat.cast_ofNat] at *
    exact ⟨h₁, by linarith⟩
  | node K M hM t ih =>
    obtain ⟨hk,ht⟩ := h
    have h₁ : (1 : ℝ) ≤ Real.sqrt K := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
    have h₂ : (1 : ℝ) ≤ M := by exact_mod_cast hM
    obtain ⟨b,j⟩ := j
    cases b with
    | false =>
      have h₃ := up_mul K (scale t (half k) j + M)
      rw [Nat.cast_add] at h₃
      have h₄ := ih ht (half k) j
      simp only [Plan.sigma, scale]
      constructor
      · exact le_trans (by gcongr; exact h₄.1) h₃.1
      · have hm := one_le_mul_of_one_le_of_one_le h₁ h₂
        linarith only [h₃.2, hm, mul_le_mul_of_nonneg_left h₄.2 (Real.sqrt_nonneg K)]
    | true =>
      have h₃ := up_mul K (M^2)
      rw [Nat.cast_pow] at h₃
      simp only [Plan.sigma, scale]
      have hm := one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ h₂ (n := 2))
      exact ⟨h₃.1, by linarith only [hm,h₃.2]⟩

def radius (t : Plan) (k A : ℕ) (j : t.Slot) :=
  2600 * scale t k j * up (A + t.label k j)

theorem radius_bounds {t : Plan} (ht : Positive t) (k : ℕ) {n A : ℕ}
    (hn : 128 ≤ n) (ha : 1 ≤ A) (j : t.Slot) :
    2 * t.radius k n A j ≤ (radius t k A j : ℝ) ∧
    (radius t k A j : ℝ) ≤ 104 * t.radius k n A j := by
  have h₁ := scale_bounds t ht k j
  have hs := t.sigma_nonneg k j
  have hx : Real.sqrt A ≤ Real.sqrt ((↑A : ℝ) + t.label k j) := by gcongr; simp
  have hy : (1 : ℝ) ≤ Real.sqrt A := Real.one_le_sqrt.mpr (by exact_mod_cast ha)
  have h₂ := up_lower (A + t.label k j)
  have h₃ := up_upper (A + t.label k j)
  rw [Nat.cast_add] at h₂ h₃
  unfold radius Plan.radius
  push_cast
  constructor
  · have h : Real.sqrt (A + (t.label k j : ℝ)) +
        Real.sqrt ((n : ℝ)*A / ↑(n/64 : ℕ)) ≤ 13 * up (A+t.label k j) := by
      linarith [sample_sqrt_le hn A]
    calc
      _ ≤ 2 * (100 * (scale t k j : ℝ) * (13 * up (A+t.label k j))) := by
        gcongr; exact h₁.1
      _ = _ := by ring
  · have h : (up (A+t.label k j) : ℝ) ≤ 2 * (Real.sqrt (A + (t.label k j : ℝ)) +
        Real.sqrt ((n : ℝ)*A / ↑(n/64 : ℕ))) := by
      linarith [Real.sqrt_nonneg ((n : ℝ)*A / ↑(n/64 : ℕ))]
    calc
      _ ≤ 2600 * (2*t.sigma k j) * (2 * (Real.sqrt (A + (t.label k j : ℝ)) +
            Real.sqrt ((n : ℝ)*A / ↑(n/64 : ℕ)))) := by gcongr; exact h₁.2
      _ = _ := by ring

def digits (p : ℕ) (t : Plan) (k A : ℕ) (j : t.Slot) :=
  Nat.clog p (2 * radius t k A j + 1)

theorem digits_total {p T n A : ℕ} [hp : Fact p.Prime] (ht : 1 ≤ T)
    (hn : 128 ≤ n) (ha : 1 ≤ A) :
    let k := Nat.clog 2 n
    let t := (Layout.dyadic p T k).plan
    Layout.readCost p (digits p t k A) ≤ (4 * p * (104 * radiusConstant p)) * Nat.sqrt (n*A) := by
  intro k t
  have hsum : ∑ j, (radius t k A j : ℝ) ≤
      ↑(104 * radiusConstant p : ℕ) * Real.sqrt (↑(n*A) : ℝ) := by
    refine (sum_le_sum (fun j _ ↦ (radius_bounds (positive_plan p T k) k hn ha j).2)).trans ?_
    rw [← Finset.mul_sum, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Layout.radius_sum ht hn ha) (by norm_num)
  have h := reads_total hp.out.two_le (fun j ↦ (radius t k A j : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) hsum
  have he (j) : reads p (radius t k A j) = digits p t k A j := by
    unfold reads digits
    rw [show (2:ℝ)*radius t k A j = ↑(2*radius t k A j : ℕ) by push_cast; rfl,
      Nat.floor_natCast]
  simpa only [he] using h

end SparseCounting.Expansion
