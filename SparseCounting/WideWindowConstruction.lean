import SparseCounting.WideWindowFrontier
import SparseCounting.WideWindowScoreRate

/-!
# Existence and quantitative bounds for the polynomial product trees
-/

noncomputable section
namespace SparseCounting.Wide.Window

namespace Tree
variable {s : Shape} {d a : ℕ}

def limits (t : Tree s) (d a : ℕ) := t.depth ≤ d ∧ t.arity ≤ a

theorem limits.mono {t : Tree s} {d' a' : ℕ} (h : t.limits d a) (hd : d ≤ d') (ha : a ≤ a') :
    t.limits d' a' := ⟨h.1.trans hd,h.2.trans ha⟩

theorem limits.fork {e : Step} {x : Tree e.ordinary} {y : Tree e.switched}
    (hx : x.limits d a) (hy : y.limits d a) (ha : e.c+2 ≤ a) :
    (Tree.fork e x y).limits (d+1) a :=
  ⟨Nat.succ_le_succ (max_le hx.1 hy.1),max_le ha (max_le hx.2 hy.2)⟩

end Tree

namespace Frontier
variable {x y z d a : ℕ} {f : Frontier x y z}

def limits (f : Frontier x y z) (d a : ℕ) :=
  f.X.limits d a ∧ f.Y.limits d a ∧ f.Z.limits d a

theorem limits.mono (h : f.limits d a) {d' a' : ℕ} (hd : d ≤ d') (ha : a ≤ a') :
    f.limits d' a' :=
  ⟨h.1.mono hd ha,h.2.1.mono hd ha,h.2.2.mono hd ha⟩

theorem limits.incX (h : f.limits d a) (ha : x+y+z+1 ≤ a) :
    f.incX.limits (d+1) a := by
  have hx := f.hx
  unfold limits Frontier.incX
  refine ⟨h.1.mono (by omega) le_rfl,Tree.limits.fork h.2.1 h.1 ?_,
    Tree.limits.fork h.2.2 h.1 ?_⟩ <;> simp only [Step.c,copies] <;> omega

theorem limits.incY (h : f.limits d a) (ha : x+y+z+1 ≤ a) :
    f.incY.limits (d+1) a := by
  have hy := f.hy
  unfold limits Frontier.incY
  refine ⟨Tree.limits.fork h.1 h.2.1 ?_,h.2.1.mono (by omega) le_rfl,
    Tree.limits.fork h.2.2 h.2.1 ?_⟩ <;> simp only [Step.c,copies] <;> omega

theorem limits.incZ (h : f.limits d a) (ha : x+y+z+1 ≤ a) :
    f.incZ.limits (d+1) a := by
  have hz := f.hz
  unfold limits Frontier.incZ
  refine ⟨Tree.limits.fork h.1 h.2.2 ?_,Tree.limits.fork h.2.1 h.2.2 ?_,
    h.2.2.mono (by omega) le_rfl⟩ <;> simp only [Step.c,copies] <;> omega

variable {n : ℕ}

def cycle (u : Frontier n n (2*n)) : Frontier (n+1) (n+1) (2*(n+1)) :=
  u.incX.incY.incZ.incZ

theorem score_cycle (u : Frontier n n (2*n)) :
    u.cycle.score = Score.cycle n u.score := by
  unfold cycle
  rw [score_Z,score_Z,score_Y,score_X]
  push_cast
  rw [show (n:ℝ)+n+2*n-1 = 4*n-1 by ring,
    show (n:ℝ)+1+n+2*n-1 = 4*n by ring,
    show (n:ℝ)+1+(n+1)+2*n-1 = 4*n+1 by ring,
    show (n:ℝ)+1+(n+1)+(2*n+1)-1 = 4*n+2 by ring]
  rfl

def stages : (k : ℕ) → Frontier (k+1) (k+1) (2*(k+1))
  | 0 => initial
  | k+1 => (stages k).cycle

theorem score_stages (k : ℕ) : (stages k).score = Score.iter k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stages,score_cycle,ih,Nat.cast_succ,Score.iter]

theorem limits_stages (k : ℕ) : (stages k).limits (4*k) (4*(k+1)) := by
  induction k with
  | zero => exact ⟨⟨le_rfl,by decide⟩,⟨le_rfl,by decide⟩,⟨le_rfl,by decide⟩⟩
  | succ k ih =>
    have h := ih.mono le_rfl (by omega : 4*(k+1) ≤ 4*(k+1+1))
    exact (((h.incX (by omega)).incY (by omega)).incZ (by omega)).incZ (by omega)

end Frontier

/-- Legal tree for P(n,n) with a bound on both depth and fanout. -/
theorem tree_exists {n : ℕ} (hn : 0 < n) :
    ∃ t : Tree (.Z n n), t.score = (Score.scores n).z ∧ t.limits (4*(n-1)) (4*n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨(Frontier.stages k).Z,congrArg Score.Triple.z (Frontier.score_stages k),
    (Frontier.limits_stages k).2.2⟩

/-- The strict width exponent is available at every sufficiently large length. -/
theorem trees_eventually {α : ℝ} (ha : 0 ≤ α) (hb : α < 1/2) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∃ t : Tree (.Z n n),
      α * Real.log (↑(2*n-1 : ℕ) : ℝ) < 2 * t.score ∧ t.limits (4*(n-1)) (4*n) := by
  obtain ⟨N,hN,h⟩ := Score.eventually_paired ha hb
  refine ⟨N,hN,fun n hn => ?_⟩
  obtain ⟨t,he,hl⟩ := tree_exists (show 0 < n by omega)
  exact ⟨t,by rw [he]; exact h n hn,hl⟩

end SparseCounting.Wide.Window
