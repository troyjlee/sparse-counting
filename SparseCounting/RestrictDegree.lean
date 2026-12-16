import SparseCounting.Pins

/-!
# Degree after a random restriction
-/

noncomputable section
open Finset
namespace SparseCounting
variable {K : Type*} [Field K] {n m b h d s : ℕ}

theorem pin_factor (i : Fin n) (b : ℕ) :
    Sparse (fun z : Bits m ↦ bit K (pin b z i)) 1 1 := by
  unfold pin
  by_cases hi : i.val < m
  · simp only [dite_eq_left hi]
    exact Sparse.coord _
  · simp only [dite_eq_right hi]
    exact (Sparse.const _).mono (by decide) le_rfl

theorem pin_term (b : ℕ) (σ : Equiv.Perm (Fin n)) (c : K) (S : Finset (Fin n))
    (hl : h ≤ S.card → ¬ survives m b S σ) :
    Sparse (fun z : Bits m ↦ c * monomial K S (restrictBits b σ z)) (h-1) 1 := by
  by_cases he : h ≤ S.card
  · have hx := hl he
    unfold survives at hx
    push Not at hx
    obtain ⟨i, hi, hi'⟩ := hx
    refine ((Sparse.zero (n := m) (K := K) (h-1)).mono le_rfl (by decide : 0 ≤ 1)).congr ?_
    intro z
    have hz : bit K (restrictBits b σ z i) = 0 := by
      simp [restrictBits, pin, show ¬(σ i).val < m by omega, not_lt.mpr hi', bit]
    rw [monomial, prod_eq_zero hi hz, mul_zero]
  · have hm := Sparse.prod S (fun i (z : Bits m) ↦ bit K (pin b z (σ i)))
      (fun _ ↦ 1) (fun _ ↦ 1) (fun i _ ↦ pin_factor (σ i) b)
    simp only [sum_const, smul_eq_mul, mul_one, prod_const_one] at hm
    exact ((Sparse.const c).mul hm).mono (by omega) le_rfl

theorem Sparse.restrict_bound [NeZero n] {f : Bits n → K} (hf : Sparse f d s)
    (hb : m+b ≤ n) (hh : 2*h ≤ n) :
    chance (fun σ : Equiv.Perm (Fin n) ↦ ¬ Sparse
      (fun z : Bits m ↦ f (restrictBits b σ z)) (h-1) s) ≤
        if d < h then 0 else s * (2 * ((↑(m+b : ℕ) : ℝ) / n)^h) := by
  obtain ⟨I, fi, c, v, hs, hv, he⟩ := hf
  let Bad (i : I) (σ : Equiv.Perm (Fin n)) := h ≤ (v i).card ∧ survives m b (v i) σ
  have hbad (i : I) : chance (Bad i) ≤
      if d < h then 0 else 2 * ((↑(m+b : ℕ) : ℝ) / n)^h := by
    split
    · exact (chance_false _ (fun _ hi ↦ by have := hi.1; have := hv i; omega)).le
    · by_cases hi : h ≤ (v i).card
      · exact (chance_mono (fun _ hσ ↦ hσ.2)).trans (survival_bound m b hb hh _ hi)
      · rw [chance_false _ (fun _ he ↦ hi he.1)]
        positivity
  refine le_trans (chance_mono ?_) ((chance_exists_le Bad hbad).trans ?_)
  · intro σ hσ
    by_contra! hn
    have ht (i : I) (_ : i ∈ univ) :=
      pin_term (m := m) (h := h) b σ (c i) (v i) (fun h1 h2 ↦ hn i ⟨h1,h2⟩)
    have hu := Sparse.sum univ (fun i (z : Bits m) ↦ c i * monomial K (v i)
      (restrictBits b σ z)) ht
    apply hσ
    exact (hu.mono le_rfl (by simpa using hs)).congr fun z ↦ (he _).symm
  · split
    · simp
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

end SparseCounting
