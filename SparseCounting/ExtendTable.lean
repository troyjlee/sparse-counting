import SparseCounting.ModOutput
import SparseCounting.CountBound

/-!
# Transporting a predictor to a field of the same characteristic

Only the coefficients change. The tags and supports stay fixed.
-/

noncomputable section
namespace SparseCounting
namespace Table
variable {K L : Type} [Field K] [Field L] {n q : ℕ}

def map (P : Table n K) (φ : K →+* L) : Table n L where
  size := P.size
  label := P.label
  vars := P.vars
  coeff := φ ∘ P.coeff

theorem eval_map (P : Table n K) (φ : K →+* L) (z : Bits n) (j : Fin (n+1)) :
    (P.map φ).eval z j = φ (P.eval z j) := by
  have hb (b : Bool) : φ (bit K b) = bit L b := by cases b <;> simp [bit]
  simp only [eval, map, term, Function.comp_apply, map_sum, apply_ite φ, map_mul,
    map_prod, hb, map_zero]
  rfl

theorem Correct.map {P : Table n K} {z : Bits n} (h : P.Correct z) (φ : K →+* L) :
    (P.map φ).Correct z := by
  intro j
  rw [eval_map,h j]
  split <;> simp

theorem CorrectMod.map {P : Table n K} {z : Bits n} (h : P.CorrectMod q z) (φ : K →+* L) :
    (P.map φ).CorrectMod q z := by
  rw [correctMod_iff] at h ⊢
  intro j
  rw [eval_map,h j]
  split <;> simp

end Table

theorem counting_field (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a : ℝ), 1 ≤ a →
      ∃ (d : ℕ) (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Table n K),
        (d : ℝ) ≤ C * Real.sqrt (n * a) ∧
        (∀ i, (P i).size ≤ 2^d) ∧ (∀ i, (P i).DegreeLE d) ∧
        ∀ z, chance (fun i ↦ ¬ (P i).Correct z) ≤ (2 : ℝ)^(-a) := by
  obtain ⟨C,hC,h⟩ := counting_real p
  refine ⟨C,hC,?_⟩
  intro n a ha
  obtain ⟨d,Ω,fi,ne,P,hd,hs,hu,hp⟩ := h n a ha
  let φ := ZMod.castHom (dvd_refl p) K
  refine ⟨d,Ω,fi,ne,fun i ↦ (P i).map φ,hd,hs,hu,?_⟩
  intro z
  exact (chance_mono fun i hi hgood ↦ hi (hgood.map φ)).trans (hp z)

end SparseCounting
