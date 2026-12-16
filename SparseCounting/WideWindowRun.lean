import SparseCounting.WideWindowBudget
import SparseCounting.WideTypeSize

/-!
# From a finite tree restriction to the two scaled circuits

The layer hypothesis is needed only for admissible lengths and
orders in the range chosen by `Padding.order_range`. Both branches
use the same length, the same target shape and the same gate budget.
-/

noncomputable section
namespace SparseCounting.Wide.Window.Tree
open Padding

variable {s : Shape} (t : Tree s)

/-- One level of the actual scaled reduction over the free coefficient ring. -/
def LayerAt (M u q P e n m : ℕ) :=
  Layer (Cyclo.source q (inputs n m)) (t.H M * t.H M) (t.S M) (t.I M)
    (t.lam M u) (t.mu M u) (t.rho M u q) ((M+1)^P)
    ((q : Cyclo.Ext (Free n m) q)^e)

/-- A finite restriction of the predicted scale and polynomial overhead. -/
def FiniteLayers (u : ℕ) := ∃ P M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → t.Admissible M u →
  ∀ q : ℕ, InRange M u q → ∀ n m : ℕ, t.LayerAt M u q P (2*t.e1 M u) n m

/-- A more flexible version allowing any polynomial scale exponent. -/
def Layers (u : ℕ) := ∃ P M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → t.Admissible M u →
  ∀ q : ℕ, InRange M u q → ∀ n m : ℕ, ∃ e ≤ (M+1)^P, t.LayerAt M u q P e n m

/-- The parameters supplied by the stage and slope estimates. -/
def Sizes (α : ℝ) (u k D : ℕ) :=
  ∀ J : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ M : ℕ,
    J ≤ M ∧ t.Admissible M u ∧ M+1 ≤ (Nat.clog 2 n+1)^2 ∧
    n ≤ t.side M u k ∧ t.side M u k ≤ n*(Nat.clog 2 n+1)^D ∧
    (n:ℝ)^α ≤ t.width M u k

variable {t} {M u k q P P' e n m D : ℕ} {α : ℝ}

theorem LayerAt.weaken (h : t.LayerAt M u q P e n m) (hp : P ≤ P') :
    t.LayerAt M u q P' e n m := by
  intro j S x y hc hg
  obtain ⟨T,a,b,ht,hc',ha,hz⟩ := h j S x y hc hg
  have hpow := Nat.pow_le_pow_right (Nat.succ_pos M) hp
  exact ⟨T,a,b,ht.weaken (Nat.mul_le_mul_left _ hpow),hc',ha,
    fun z => (hz z).weaken (Nat.mul_le_mul_left _ hpow)⟩

theorem FiniteLayers.layers (h : t.FiniteLayers u) : t.Layers u := by
  obtain ⟨P,M₀,h⟩ := h
  refine ⟨P+2,max M₀ (2*(1+Fintype.card t.Node*3)),fun M hM g q hq n m => ?_⟩
  obtain ⟨h₀,hM⟩ := max_le_iff.mp hM
  refine ⟨2*t.e1 M u,?_,(h M h₀ g q hq n m).weaken (by omega)⟩
  have hbound := Nat.mul_le_mul_left 2 g.e1_le
  rw [← mul_assoc] at hbound
  refine (hbound.trans (Nat.mul_le_mul_right _ hM)).trans ?_
  rw [← sq]
  exact (Nat.pow_le_pow_left (Nat.le_succ M) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos M) (by omega))

/-- The concrete estimates feed the recursive construction and gate bound. -/
theorem LayerAt.run (g : t.Admissible M u) (hq : InRange M u q)
    (h : t.LayerAt M u q P e n m) (he : e ≤ (M+1)^P)
    (hM : M+1 ≤ (Nat.clog 2 n+1)^2) (hn : n ≤ t.side M u k)
    (hm : m ≤ t.width M u k) (hn' : t.side M u k ≤ n*(Nat.clog 2 n+1)^D) :
    Run n m (Padding.budget D k P (t.rhoExponent u) u n ^ (k+3)) q := by
  obtain ⟨hl,hr⟩ := g.rho_bounds (Nat.zero_lt_of_lt hq.1) hq.2
  exact to_run h he hl hr g.H_pos g.lam_pos (t.S_pos M) (t.I_pow_le_S M)
    hM hn hm hn' u

theorem Sizes.scaled (hs : t.Sizes α u k D) (hl : t.Layers u) : ScaledFamily α := by
  obtain ⟨P,M₀,hl⟩ := hl
  obtain ⟨n₀,h₀⟩ := hs M₀
  refine ⟨n₀,(Padding.factor D k)^(k+3),Padding.degree D P (t.rhoExponent u) u*(k+3),?_⟩
  intro n m hn _ hm
  obtain ⟨M,hM,g,hidx,hside,hside',hwidth⟩ := h₀ n hn
  have hm' : m ≤ t.width M u k := by exact_mod_cast (hm.trans hwidth)
  have hrun (q : ℕ) (hq : InRange M u q) :
      Run n m (Padding.budget D k P (t.rhoExponent u) u n ^ (k+3)) q := by
    obtain ⟨e,he,h⟩ := hl M hM g q hq n m
    exact h.run g hq he hidx hside hm' hside'
  have h₂ := order_range g.hM (by decide : 1 < 2) (by decide) u
  have h₃ := order_range g.hM (by decide : 1 < 3) (by decide) u
  refine ⟨M^(2*u+2),?_⟩
  dsimp only
  rw [← Padding.budget_pow]
  exact ⟨order_budget hidx h₂ _ _ _ _,order_budget hidx h₃ _ _ _ _,
    hrun _ h₂,hrun _ h₃⟩

theorem Sizes.fast (hs : t.Sizes α u k D) (ha : α ≤ 1) (hl : t.FiniteLayers u) :
    Fast α := (hs.scaled hl.layers).fast ha

end SparseCounting.Wide.Window.Tree
