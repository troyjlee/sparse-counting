import SparseCounting.Sparse

/-!
# Interpolation on the bottom and top layers of the Boolean cube
-/

open Finset
namespace SparseCounting
variable {n d s : ℕ} {K : Type*} [Field K]

def ones (z : Bits n) : Finset (Fin n) := univ.filter fun i ↦ z i = true

def vertex (u : Finset (Fin n)) : Bits n := fun i ↦ decide (i ∈ u)

theorem ones_vertex (u : Finset (Fin n)) : ones (vertex u) = u := by
  ext i
  simp [ones, vertex]

theorem vertex_ones (z : Bits n) : vertex (ones z) = z := by
  funext i
  simp [vertex, ones]

theorem mono_vertex (u v : Finset (Fin n)) :
    monomial K u (vertex v) = if u ⊆ v then 1 else 0 := by
  by_cases h : u ⊆ v
  · rw [ite_eq_left h]
    exact prod_eq_one fun i hi ↦ by simp [bit, vertex, h hi]
  · rw [ite_eq_right h]
    obtain ⟨i, hi, hn⟩ := not_subset.mp h
    exact prod_eq_zero hi (by simp [bit, vertex, hn])

abbrev Bottom (n d : ℕ) := {u : Finset (Fin n) // u.card ≤ d}

def cubeEval (c : Bottom n d → K) (z : Bits n) : K :=
  ∑ u, c u * monomial K u.val z

/-- The matrix of evaluation at the bottom layers is triangular with unit diagonal. -/
theorem cubeEval_zero (c : Bottom n d → K)
    (h : ∀ z, (ones z).card ≤ d → cubeEval c z = 0) : c = 0 := by
  funext u
  change c u = 0
  obtain ⟨u, hu⟩ := u
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    have hv := h (vertex u) (by rw [ones_vertex]; exact hu)
    unfold cubeEval at hv
    rw [sum_eq_single (⟨u,hu⟩ : Bottom n d)] at hv
    · simpa [mono_vertex] using hv
    · intro v _ hn
      rw [mono_vertex]
      by_cases hvu : v.val ⊆ u
      · have hss : v.val ⊂ u :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hvu, fun he ↦ hn (Subtype.ext he)⟩
        rw [ih v.val hss v.property, zero_mul]
      · rw [ite_eq_right hvu, mul_zero]
    · simp

theorem Sparse.bottom_zero {f : Bits n → K} (hf : Sparse f d s)
    (h : ∀ z, (ones z).card ≤ d → f z = 0) : ∀ z, f z = 0 := by
  classical
  obtain ⟨I, fi, c, v, _, hv, he⟩ := hf
  let w (i : I) : Bottom n d := ⟨v i, hv i⟩
  let a (u : Bottom n d) := ∑ i with w i = u, c i
  have ha (z) : f z = cubeEval a z := by
    rw [he, ← sum_fiberwise univ w]
    refine sum_congr rfl fun u _ ↦ ?_
    unfold a
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [← (mem_filter.mp hi).2]
  have hz := cubeEval_zero a (fun z hu ↦ (ha z).symm.trans (h z hu))
  intro z
  rw [ha, hz]
  simp [cubeEval]

def flipBits (z : Bits n) : Bits n := fun i ↦ !(z i)

theorem flipBits_twice (z : Bits n) : flipBits (flipBits z) = z := by
  funext i
  simp [flipBits]

theorem ones_flipBits (z : Bits n) : (ones (flipBits z)).card = n - (ones z).card := by
  have he : ones (flipBits z) = (ones z)ᶜ := by
    ext i
    simp [ones, flipBits]
  rw [he, card_compl, Fintype.card_fin]

theorem Sparse.flip {f : Bits n → K} (hf : Sparse f d s) :
    ∃ t, Sparse (fun z ↦ f (flipBits z)) d t := by
  classical
  obtain ⟨I, fi, c, v, _, hv, he⟩ := hf
  have hbit (i : Fin n) : Sparse (fun z : Bits n ↦ bit K (flipBits z i)) 1 2 := by
    have h1 := (Sparse.const (n := n) (-1 : K)).mul (Sparse.coord (K := K) i)
    refine ((Sparse.const (n := n) (1 : K)).mono (by decide : 0 ≤ 1) le_rfl).add h1
      |>.congr ?_
    intro z
    unfold flipBits
    cases z i <;> simp [bit]
  have hm (i : I) : Sparse (fun z ↦ monomial K (v i) (flipBits z)) d (2^d) := by
    have h := Sparse.prod (v i) (fun j z ↦ bit K (flipBits z j))
      (fun _ ↦ 1) (fun _ ↦ 2) (fun j _ ↦ hbit j)
    simp only [sum_const, smul_eq_mul, mul_one, prod_const] at h
    exact h.mono (hv i) (Nat.pow_le_pow_right (by decide) (hv i))
  have hsum := Sparse.sum univ (fun i z ↦ c i * monomial K (v i) (flipBits z))
    (fun i _ ↦ (Sparse.const (c i)).mul (hm i))
  rw [zero_add] at hsum
  refine ⟨_, hsum.congr ?_⟩
  intro z
  exact (he _).symm

theorem Sparse.top_zero {f : Bits n → K} (hf : Sparse f d s)
    (h : ∀ z, n - d ≤ (ones z).card → f z = 0) : ∀ z, f z = 0 := by
  obtain ⟨_, hflip⟩ := hf.flip
  intro z
  rw [← flipBits_twice z]
  exact hflip.bottom_zero (fun y hy ↦ h _ (by rw [ones_flipBits]; omega)) (flipBits z)

end SparseCounting
