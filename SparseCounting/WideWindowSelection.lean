import SparseCounting.WideTypePadding
import SparseCounting.WideWindowRestriction

/-!
# Parameter selection for every fixed exponent below one half

A single tree and a single separator exponent suffice. The only
conditional input to the circuit conclusion is the finite restriction
with those parameters.
-/

noncomputable section
namespace SparseCounting.Wide.Window

/-- Select a tree, an exponent u, a layer count k and a padding exponent D.
The size estimates are unconditional. The finite restriction, if supplied,
yields division-free integral circuits for all sizes. -/
theorem selection {α : ℝ} (ha : α < 1/2) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ t : Tree (.Z N N),
      t.limits (4*(N-1)) (4*N) ∧
      max α 0 * Real.log (↑(2*N-1 : ℕ) : ℝ) < 2*t.score ∧
      ∃ u k D : ℕ, 2 ≤ u ∧ 0 < k ∧ 2 ≤ D ∧ t.Sizes α u k D ∧
        (t.Layers u → ScaledFamily α) ∧ (t.Restrictions u → Fast α) := by
  have h₀ := le_max_right α 0
  have h₁ : max α 0 < 1/2 := max_lt ha (by norm_num)
  obtain ⟨N,hN,h⟩ := trees_eventually h₀ h₁
  obtain ⟨t,hscore,hl⟩ := h N le_rfl
  have hr : 1 < (Shape.Z N N).dim .Z := by simp only [Shape.dim]; omega
  have hz : max α 0 * Real.log (Shape.dim (.Z N N) .Z) < 2*t.score := by
    simpa only [Shape.dim,two_mul] using hscore
  obtain ⟨u,k,D,hu,hk,hD,hs⟩ := t.sizes h₀ (by linarith) hr hz
  have hs' : t.Sizes α u k D := Tree.Sizes.mono hs (le_max_left α 0)
  exact ⟨N,hN,t,hl,hscore,u,k,D,hu,hk,hD,hs',hs'.scaled,hs'.fast_of_restrictions
    (by linarith)⟩

theorem fast_of_restrictions {α : ℝ} (ha : α < 1/2)
    (h : ∀ (N : ℕ), 2 ≤ N → ∀ (t : Tree (.Z N N)) (u : ℕ), 2 ≤ u → t.Restrictions u) :
    Fast α := by
  obtain ⟨N,hN,t,_,_,u,_,_,hu,_,_,_,_,hf⟩ := selection ha
  exact hf (h N hN t u hu)

theorem fast_of_layers {α : ℝ} (ha : α < 1/2)
    (h : ∀ (N : ℕ), 2 ≤ N → ∀ (t : Tree (.Z N N)) (u : ℕ), 2 ≤ u → t.Layers u) :
    Fast α := by
  obtain ⟨N,hN,t,_,_,u,_,_,hu,_,_,_,hf,_⟩ := selection ha
  exact (hf (h N hN t u hu)).fast (by linarith)

end SparseCounting.Wide.Window
