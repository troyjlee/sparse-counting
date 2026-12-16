import SparseCounting.MatrixRead

/-!
# Reduction from functions of intersection size to majority of ANDs
-/

noncomputable section
open Matrix Finset
namespace SparseCounting
variable {K : Type} [Field K] {r n q R L S : ℕ} {ε δ : ℝ}

def HasMasks (K : Type) [Field K] (r q : ℕ) (δ : ℝ) (S : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Table r K),
    (∀ i, (P i).size ≤ S) ∧ ∀ z, chance (fun i ↦ ¬ (P i).CorrectMod q z) ≤ δ

theorem function_reduction {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (u : α → Bits r) (v : β → Bits r) (f : ℕ → K)
    {I : Finset (Fin (r+1))} (hn : 4*r ≤ n) (hr : 1 ≤ r)
    (hI : chance (fun xy : α × β ↦ weight (intersection (u xy.1) (v xy.2)) ∉ I) ≤ δ)
    (hc : ∀ s, (candidates I q s).card ≤ L)
    (hp : HasMasks K r q δ S) (hm : PRankLE (majAnd K n) ε R)
    (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    UniformRankLE (Matrix.of fun x y ↦ f (overlap (u x) (v y))) (δ + (δ + L * (ε + ε))) (S * (L * (R + R))) := by
  obtain ⟨Ω,fi,ne,P,hs,hp⟩ := hp
  obtain ⟨Δ,fj,nj,M,hdim,hpred⟩ := hm
  let C (i : Δ) (j : ℕ) := (M i).submatrix (padded (r := r) n j) (padded (r := r) n j)
  have hrank (i j) : (C i j).rank ≤ R := ((M i).rank_submatrix_le _ _).trans (hdim i)
  have herr (j : ℕ) (hj : j ≤ r+1) (x y : Bits r) :
      chance (fun i ↦ C i j x y ≠ comparison K j x y) ≤ ε := by
    rw [← compare_pad K hn hr hj x y]
    exact hpred _ _
  let D (i : Δ) (s : ℕ) := recover f (C i) (candidates I q s)
  have hdr (i s) : (D i s).rank ≤ L * (R+R) :=
    (rank_recover f (hrank i) _).trans (Nat.mul_le_mul_right _ (hc s))
  let A (w : Ω × Δ) := (P w.1).matrixRead (D w.2)
  refine uniform_exception (fun w ↦ (A w).submatrix u v) _ ?_ hI (by positivity) ?_
  · intro w
    exact ((A w).rank_submatrix_le _ _).trans (((P w.1).rank_matrixRead (hdr w.2)).trans
      (Nat.mul_le_mul_right _ (hs w.1)))
  · intro x y hx
    apply matrixRead_error (t := f (overlap (u x) (v y))) P D (u x) (v y) (hp _)
    let s := overlap (u x) (v y) % q
    have hmem : weight (intersection (u x) (v y)) ∈ candidates I q s :=
      mem_filter.mpr ⟨not_not.mp hx,rfl⟩
    exact (recover_error f C herr _ _ _ hmem).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc s)) (by positivity))

theorem walsh_from_majority {b : ℝ} {d v : ℕ} (hn : 4*r ≤ n) (hr : 1 ≤ r)
    (hb : 1 ≤ b) (hc : ∀ s, (candidates (central r (Real.sqrt (r*b))) q s).card ≤ L)
    (hp : HasMasks K r q ((2 : ℝ)^(-b)/4) (2^v))
    (hm : PRankLE (majAnd K n) ε (2^d)) (he : 0 ≤ ε)
    (hcost : (L : ℝ) * (ε+ε) ≤ (2 : ℝ)^(-b)/2) :
    UniformRankLE (walsh K r) ((2 : ℝ)^(-b)) (2^(v + Nat.clog 2 L + (d+1))) := by
  obtain ⟨M, hR, hE⟩ := function_reduction id id (fun j ↦ (-1 : K)^j)
    hn hr (overlap_tail hr hb) hc hp hm he (by positivity)
  refine ⟨M,hR.trans ?_,hE.trans (by linarith)⟩
  rw [pow_add, pow_add, mul_assoc, pow_succ, mul_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _))

end SparseCounting
