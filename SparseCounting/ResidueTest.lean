import SparseCounting.ModOutput
import SparseCounting.BandTail
import SparseCounting.LowerScale

/-!
# A majority test on consecutive residues

Label the residues of the upper half of the central band by one and all
other residues by zero. This uses only the numerical modulus q. The field
can have any characteristic.
-/

noncomputable section
open Finset
namespace SparseCounting
variable {K : Type*} [Field K] {n m q d s : ℕ}

theorem Table.read_sparse (P : Table n K) (g : Fin (n+1) → K) (hd : P.DegreeLE d)
    (hs : P.size ≤ s) : Sparse (P.read g) d s := by
  refine ⟨Fin P.size, inferInstance, fun t ↦ g (P.label t) * P.coeff t, P.vars,
    by simpa using hs, hd, ?_⟩
  intro z
  rw [read_eq_sum]
  simp only [term, monomial, mul_assoc]

theorem Table.read_mod {P : Table n K} {z : Bits n} (hg : P.CorrectMod q z)
    (g : ℕ → K) : P.read (fun j ↦ g j.val) z = g ((ones z).card % q) := by
  let k : Fin (n+1) := ⟨(weight z).val % q, (Nat.mod_le _ _).trans_lt (weight z).isLt⟩
  have he (j : Fin (n+1)) : P.eval z j = if j = k then 1 else 0 := by
    rw [(Table.correctMod_iff _ _ _).mp hg]
    simp [k, Fin.ext_iff]
  rw [Table.read]
  simp only [he, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rfl

open scoped Classical in
def residueTest (K : Type*) [Field K] (m q j : ℕ) : K :=
  if ∃ k : ℕ, m ≤ 2*k ∧ 2*k < m+q ∧ k % q = j then 1 else 0

theorem residueTest_band (z : Bits m) (hz : |imbalance z| < q) :
    residueTest K m q ((ones z).card % q) = majority K z := by
  let v := (ones z).card
  have hl : m < 2*v + q := by
    have := (abs_lt.mp hz).2
    unfold imbalance at this
    exact_mod_cast (show (m : ℝ) < 2*(v : ℝ) + q by unfold v; linarith)
  have hu : 2*v < m+q := by
    have := (abs_lt.mp hz).1
    unfold imbalance at this
    exact_mod_cast (show 2*(v : ℝ) < m+q by unfold v; linarith)
  have he : (∃ k : ℕ, m ≤ 2*k ∧ 2*k < m+q ∧ k % q = v % q) ↔ threshold m ≤ v := by
    unfold threshold
    constructor
    · rintro ⟨k, hk, hk', he⟩
      have hkv : k = v := Nat.ModEq.eq_of_abs_lt (m := q) he (by rw [abs_lt]; omega)
      omega
    · exact fun h ↦ ⟨v, by omega, hu, rfl⟩
  unfold residueTest majority
  simp only [he, v]

theorem residueTest_restricted (hmn : m ≤ n) (σ : Equiv.Perm (Fin n)) (z : Bits m)
    (hz : |imbalance z| < q) :
    residueTest K m q ((ones (restrictBits 0 σ z)).card % q) = majority K z := by
  rw [ones_restrict (b := 0) (by omega), Nat.add_zero]
  exact residueTest_band z hz

variable {Ω : Type*} {a : ℝ} {h : ℕ}

/-- A finite tradeoff before optimizing the number of free variables. -/
theorem mod_obstruction [NeZero n] (P : Ω → Table n K)
    (hd : ∀ i, (P i).DegreeLE d) (hs : ∀ i, (P i).size ≤ s)
    (he : TestBound (fun i z ↦ ¬ (P i).CorrectMod q z) ((2 : ℝ)^(-a)))
    (hm : 0 < m) (hmn : m ≤ n) (ha : Real.logb 2 3 ≤ a) (hu : a ≤ 3*m)
    (hband : m < q ∨ 128 * (m : ℝ) * a ≤ (q : ℝ)^2)
    (hh : 2*h ≤ n) (hh0 : 1 ≤ h)
    (hh' : (h : ℝ) ≤ Real.sqrt (m*a)/256 ∨ m = 1 ∧ h = 1) :
    h ≤ d ∧ ((n : ℝ) / m)^h ≤ 20 * s := by
  let g := residueTest K m q
  let f (z : Bits n) := g ((ones z).card % q)
  let F (i : Ω) := (P i).read (fun j ↦ g j.val)
  have hp (i : Ω) : Sparse (F i) d s := (P i).read_sparse _ (hd i) (hs i)
  have herr : TestBound (fun i z ↦ F i z ≠ f z) ((2 : ℝ)^(-a)) :=
    he.mono le_rfl (fun i z hi hc ↦ hi (Table.read_mod hc g))
  refine restriction_obstruction (m := m) (b := 0) F f hp herr hmn hh hm ha hu hh0 hh' ?_
  intro σ
  refine le_trans (chance_mono ?_) (band_error hm (log_three_bounds.1.trans ha) hband)
  exact fun z hz ↦ le_of_not_gt fun hlt ↦ hz (residueTest_restricted hmn σ z hlt)

end SparseCounting
