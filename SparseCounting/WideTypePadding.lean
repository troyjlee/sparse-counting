import SparseCounting.WideTypeLaw
import SparseCounting.WideWindowPadding

/-!
# Simultaneous parameter choice for the two prime powers

The tree and the three constants are fixed before prescribing a lower
threshold on the large parameter. The same admissible multiple M can be
used for every auxiliary order in the permitted range.
-/

noncomputable section
open Real
namespace SparseCounting.Wide.Window

theorem Tree.sizes {s : Shape} (t : Tree s) {α : ℝ} (ha : 0 ≤ α) (hb : α < 1)
    (hr : 1 < s.dim .Z) (hs : α * log (s.dim .Z) < 2 * t.score) :
    ∃ u k D : ℕ, 2 ≤ u ∧ 0 < k ∧ 2 ≤ D ∧
      ∀ j₀ : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∃ M : ℕ, j₀ ≤ M ∧ t.Admissible M u ∧ M+1 ≤ (Nat.clog 2 n+1)^2 ∧
          n ≤ t.side M u k ∧ t.side M u k ≤ n*(Nat.clog 2 n+1)^D ∧
          (n : ℝ)^α ≤ t.width M u k := by
  have hr' : (0 : ℝ) < log (s.dim .Z) := log_pos (by exact_mod_cast hr)
  obtain ⟨u, hu, hpos, hgap⟩ := Padding.choose_u (hout := t.hOut) hr' t.hIn_nonneg hb hs
  change 0 < t.sideRate u at hpos
  change α * t.sideRate u < t.minRate u at hgap
  obtain ⟨M₀, h₀⟩ := Tree.eventually_admissible (by omega)
    ((mul_nonneg ha hpos.le).trans_lt hgap)
  obtain ⟨k, hk, hside, hwidth⟩ := Padding.choose_k hpos hgap t.baseRate t.iRate
  obtain ⟨D,hD,hpad⟩ := Padding.multiples
    (N := fun i ↦ t.side i u k) (W := fun i ↦ t.width i u k)
    (d := t.widthError u k) (j₀ := M₀)
    hside (t.sideError_nonneg u k) ha hwidth t.denom_pos
    (fun j hj hd ↦ ⟨(h₀ j hj hd).law_side k, (h₀ j hj hd).law_width k⟩)
  refine ⟨u, k, D, hu, hk, hD, fun j₀ ↦ ?_⟩
  obtain ⟨n₀, hn⟩ := hpad j₀
  refine ⟨n₀, fun n h ↦ ?_⟩
  obtain ⟨M, hj, hM, hd, hp⟩ := hn n h
  exact ⟨M, hj, h₀ M hM hd, hp⟩

/-- Every fixed exponent strictly below one half admits a single tree
and layer count with polynomial-logarithmic padding at all large sizes. -/
theorem sizes {α : ℝ} (ha : 0 ≤ α) (hb : α < 1/2) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ t : Tree (.Z N N), t.limits (4*(N-1)) (4*N) ∧
      ∃ u k D : ℕ, 2 ≤ u ∧ 0 < k ∧ 2 ≤ D ∧
        ∀ j₀ : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          ∃ M : ℕ, j₀ ≤ M ∧ t.Admissible M u ∧ M+1 ≤ (Nat.clog 2 n+1)^2 ∧
            n ≤ t.side M u k ∧ t.side M u k ≤ n*(Nat.clog 2 n+1)^D ∧
            (n : ℝ)^α ≤ t.width M u k := by
  obtain ⟨N, hN, ht⟩ := trees_eventually ha hb
  obtain ⟨t, hs, hl⟩ := ht N le_rfl
  refine ⟨N, hN, t, hl, t.sizes ha (by linarith) ?_ ?_⟩
  · simp only [Shape.dim]
    omega
  · simpa only [Shape.dim, two_mul] using hs

end SparseCounting.Wide.Window
