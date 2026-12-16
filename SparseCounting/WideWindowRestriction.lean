import SparseCounting.WideWindowRun
import SparseCounting.WideAmplify

/-!
# Exact remaining finite restriction

Each shape in the tree, each dimension of the matrix factors, the
scale exponent, and both copy counts are fixed. The hypothesis is a
single finite restriction with a polynomial overhead on the three
transforms. Extra axes, recursive use, and return to the integers
are consequences.
-/

noncomputable section
namespace SparseCounting.Wide.Window.Tree

variable {s : Shape} (t : Tree s)

/-- The matrix restriction of equation (5), with no extra axes. -/
def RestrictionAt (M u q P n m : ℕ) :=
  Nonempty (Axis.Restriction (Cyclo.source q (inputs n m))
    (Fin (t.H M * t.H M)) (Fin (t.rho M u q) × Fin (t.H M * t.H M))
    (t.S M) (t.I M) (t.S M)
    (t.S M * t.lam M u) (t.I M * t.mu M u) (t.S M * t.lam M u)
    ((q : Cyclo.Ext (Free n m) q)^(2*t.e1 M u))
    (t.H M * t.H M * t.rho M u q * t.S M ^ 2 * (M+1)^P))

def Restrictions (u : ℕ) := ∃ P M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → t.Admissible M u →
  ∀ q : ℕ, Padding.InRange M u q → ∀ n m : ℕ, t.RestrictionAt M u q P n m

variable {t} {M u k q P n m D : ℕ} {α β : ℝ}

theorem RestrictionAt.layer (h : t.RestrictionAt M u q P n m) (hM : 1 < M) :
    t.LayerAt M u q (P+1) (2*t.e1 M u) n m := by
  obtain ⟨U⟩ := h
  refine U.layer (t.mu_le M u) ?_
  rw [pow_succ (M+1) P,mul_comm 2,← mul_assoc]
  exact Nat.mul_le_mul_left _ (show 2 ≤ M+1 by omega)

theorem Restrictions.finite (h : t.Restrictions u) : t.FiniteLayers u := by
  obtain ⟨P,M₀,h⟩ := h
  exact ⟨P+1,M₀,fun M hM g q hq n m => (h M hM g q hq n m).layer g.hM⟩

theorem Sizes.mono (hs : t.Sizes β u k D) (ha : α ≤ β) : t.Sizes α u k D := by
  intro J
  obtain ⟨n₀,h₀⟩ := hs J
  refine ⟨max n₀ 1,fun n hn => ?_⟩
  obtain ⟨M,hj,g,hidx,hside,hside',hwidth⟩ := h₀ n (by omega)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact ⟨M,hj,g,hidx,hside,hside',
    (Real.rpow_le_rpow_of_exponent_le hn' ha).trans hwidth⟩

theorem Sizes.fast_of_restrictions (hs : t.Sizes α u k D) (ha : α ≤ 1)
    (h : t.Restrictions u) : Fast α :=
  hs.fast ha h.finite

end SparseCounting.Wide.Window.Tree
