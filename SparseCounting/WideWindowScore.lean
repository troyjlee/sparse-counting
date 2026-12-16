import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scores of the three orientations of the polynomial product

Section 4 of the ring argument. In a cycle the lengths go from
(n,n,2n) to (n+1,n+1,2n+2) by increasing X, Y, Z, Z in order.
For a shared input the switching probability is the output size
of the exceptional child divided by the total output size. For a
shared output the children have equal probabilities and the gain
is log((c+2)/c).
-/

noncomputable section
open Real
namespace SparseCounting.Wide.Window.Score

structure Triple where
  x : ℝ
  y : ℝ
  z : ℝ

def below (s t : Triple) := s.x ≤ t.x ∧ s.y ≤ t.y ∧ s.z ≤ t.z

theorem below.trans {x y z : Triple} (h : below x y) (g : below y z) : below x z :=
  ⟨h.1.trans g.1,h.2.1.trans g.2.1,h.2.2.trans g.2.2⟩

def mix (d x y : ℝ) := x + (y-x)/d

def gain (c : ℝ) := log ((c+2)/c)

def input (c old switched x y : ℝ) :=
  (1 - switched/(c*(old+1)))*x + switched/(c*(old+1))*y

def output (c x y : ℝ) :=
  (1 - 1/(c+2))*x + 1/(c+2)*y + gain c

/-- Here c is the total of the three *old* lengths minus one. -/
def incX (c x y z : ℝ) (s : Triple) : Triple :=
  ⟨s.x,output c s.y s.x,input c (x+y-1) z s.z s.x⟩

def incY (c x y z : ℝ) (s : Triple) : Triple :=
  ⟨output c s.x s.y,s.y,input c (x+y-1) z s.z s.y⟩

def incZ (c x y z : ℝ) (s : Triple) : Triple :=
  ⟨input c z (x+y-1) s.x s.z,input c z (x+y-1) s.y s.z,s.z⟩

def cycle (n : ℝ) (s : Triple) :=
  let x := incX (4*n-1) n n (2*n) s
  let y := incY (4*n) (n+1) n (2*n) x
  let z := incZ (4*n+1) (n+1) (n+1) (2*n) y
  incZ (4*n+2) (n+1) (n+1) (2*n+1) z

/-- A denominator form in which the four steps admit uniform bounds. -/
def finish (p x z : ℝ) := mix (p+4) (mix (p+1) x z) z

def reduced (p : ℝ) (s : Triple) : Triple :=
  let y := mix (p+1) s.y s.x + gain (p-1)
  let z := mix (p-1) s.z s.x
  let x := mix (p+2) s.x y + gain p
  let w := mix (p+2) z y
  ⟨finish p x w,finish p y w,w⟩

theorem output_mix (c x y : ℝ) : output c x y = mix (c+2) x y + gain c := by
  unfold output mix
  ring

theorem input_mix {c m v d : ℝ} (h : v/(c*(m+1)) = 1/d) (x y : ℝ) :
    input c m v x y = mix d x y := by
  rw [input,h,mix]
  ring

theorem cycle_eq {n : ℝ} (hn : 1 ≤ n) (s : Triple) :
    cycle n s = reduced (4*n) s := by
  have hn' : 0 < n := by linarith
  have hc : 0 < 4*n-1 := by linarith
  have h1 : 2*n / ((4*n-1)*(n+n-1+1)) = 1/(4*n-1) := by
    rw [sub_add_cancel]
    field_simp
    ring
  have h2 : 2*n / (4*n*(n+1+n-1+1)) = 1/(4*n+2) := by
    rw [sub_add_cancel]
    field_simp
    ring
  have h3 : ((n+1)+(n+1)-1) / ((4*n+1)*(2*n+1)) = 1/(4*n+1) := by
    field_simp
    ring
  have h4 : ((n+1)+(n+1)-1) / ((4*n+2)*(2*n+1+1)) = 1/(4*n+4) := by
    field_simp
    ring
  simp only [cycle,incX,incY,incZ,output_mix,input_mix h1,input_mix h2,
    input_mix h3,input_mix h4,show 4*n-1+2 = 4*n+1 by ring,reduced,finish]

theorem mix_mono {d x x' y y' : ℝ} (hd : 1 ≤ d) (hx : x ≤ x') (hy : y ≤ y') :
    mix d x y ≤ mix d x' y' := by
  have hd' : 0 < d := by linarith
  unfold mix
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hx)]

theorem finish_mono {p x y z w : ℝ} (hp : 4 ≤ p) (hx : x ≤ y) (hz : z ≤ w) :
    finish p x z ≤ finish p y w :=
  mix_mono (by linarith) (mix_mono (by linarith) hx hz) hz

theorem reduced_mono {p : ℝ} (hp : 4 ≤ p) {s t : Triple} (hst : below s t) :
    below (reduced p s) (reduced p t) := by
  obtain ⟨hx,hy,hz⟩ := hst
  have hy' := add_le_add_left (mix_mono (show 1 ≤ p+1 by linarith) hy hx) (gain (p-1))
  have hx' := add_le_add_left (mix_mono (show 1 ≤ p+2 by linarith) hx hy') (gain p)
  have hw := mix_mono (show 1 ≤ p+2 by linarith) (mix_mono (by linarith : 1 ≤ p-1) hz hx) hy'
  exact ⟨finish_mono hp hx' hw,finish_mono hp hy' hw,hw⟩

def bias (t : ℝ) : Triple := ⟨1/2+t,1/2+t,t⟩

theorem bias_mono {s t : ℝ} (h : s ≤ t) : below (bias s) (bias t) :=
  ⟨by simp [bias,h],by simp [bias,h],h⟩

def iter : ℕ → Triple
  | 0 => ⟨0,0,0⟩
  | k+1 => cycle ((k:ℝ)+1) (iter k)

def scores (n : ℕ) := iter (n-1)

theorem scores_succ {n : ℕ} (hn : 0 < n) :
    scores (n+1) = reduced (4*n) (scores n) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change cycle ((n:ℝ)+1) (iter n) = reduced (4 * (n.succ:ℝ)) (iter n)
  rw [Nat.cast_succ, cycle_eq (show 1 ≤ (n:ℝ)+1 by simp)]

end SparseCounting.Wide.Window.Score
