import SparseCounting.SwapPrice

/-!
# Placing the second phase on a symmetric trapezoid

The two inputs are p and q, the remote outputs are -q and -p.
The auxiliary site z lies on both diagonals of the trapezoid with
upper edge c,d and lower edge -q,-p. At this site the two
semiperimeters simplify to the sum of two distances.
-/

noncomputable section
namespace SparseCounting
namespace Fourier
namespace Plane

def reflect (x : Point) : Point := (-x.1,x.2)
def far (w l t : ℝ) : Point := (-t*w,t*l)
def crossing (l t : ℝ) : Point := (0,-t*l/(2*t+1))

theorem len_sq (p q : Point) : len p q ^ 2 = (p.1-q.1)^2 + (p.2-q.2)^2 :=
  Real.sq_sqrt (by positivity)

theorem len_symm (p q : Point) : len p q = len q p := by
  unfold len
  congr 1
  ring

theorem len_scale {p q : Point} (a b : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hx : p.1-q.1 = t*a) (hy : p.2-q.2 = t*b) : len p q = t*Real.sqrt (a^2+b^2) := by
  rw [len,hx,hy,mul_pow,mul_pow,← mul_add, Real.sqrt_mul (by positivity),Real.sqrt_sq ht]

theorem len_reflect (p q : Point) : len (reflect p) (reflect q) = len p q := by
  simp only [len,reflect]
  congr 2
  ring

theorem reflect_neg (p : Point) : reflect (-p) = -reflect p := rfl

theorem reflect_left (w l : ℝ) : reflect (left w l) = right w l := by
  ext <;> simp [reflect,left,right]
  ring

theorem reflect_crossing (l t : ℝ) : reflect (crossing l t) = crossing l t := by
  simp [crossing,reflect]

theorem radial (w l : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    len (far w l t) 0 = t * Real.sqrt (l^2+w^2) := by
  have h := len_scale (p := far w l t) (q := 0) (-w) l ht
    (by simp [far]) (by simp [far])
  simpa only [neg_sq,add_comm (w^2)] using h

theorem on_diagonal (w l : ℝ) {t : ℝ} (ht : 0 < t) :
    len (left w 0) (crossing l t) + len (-(far w l t)) (crossing l t) =
      len (left w 0) (-(far w l t)) := by
  let c := left w 0
  let b := -(far w l t)
  let z := crossing l t
  have hd : 0 < 2*t+1 := by positivity
  have h1 : len c z = (1/(2*t+1)) * len c b := by
    apply len_scale (c.1-b.1) (c.2-b.2) (by positivity)
    all_goals simp [c,b,z,left,crossing,far]; field_simp
    all_goals ring
  have h2 : len b z = (2*t/(2*t+1)) * len c b := by
    rw [len_symm b z]
    apply len_scale (c.1-b.1) (c.2-b.2) (by positivity)
    all_goals simp [c,b,z,left,crossing,far]; field_simp
    all_goals ring
  change len c z + len b z = len c b
  rw [h1,h2,← add_mul,← add_div,add_comm (1:ℝ),div_self hd.ne',one_mul]

theorem trapezoid (w l : ℝ) {t : ℝ} (ht : 0 < t) :
    let c := left w 0
    let d := right w 0
    let p := far w l t
    let q := reflect p
    let z := crossing l t
    semi c (-q) z + semi d (-p) z = len c (-q) + len c (-p) := by
  dsimp only [semi]
  rw [← reflect_left w 0,← reflect_neg]
  have hi : len (reflect (left w 0)) (crossing l t) = len (left w 0) (crossing l t) := by
    simpa only [reflect_crossing] using len_reflect (left w 0) (crossing l t)
  have hj : len (reflect (-far w l t)) (crossing l t) = len (-far w l t) (crossing l t) := by
    simpa only [reflect_crossing] using len_reflect (-far w l t) (crossing l t)
  have hk : len (reflect (left w 0)) (-far w l t) =
      len (left w 0) (reflect (-far w l t)) := by
    simpa [reflect,len] using len_reflect (left w 0) (reflect (-far w l t))
  rw [hi,hj,hk]
  linarith [on_diagonal w l ht]

end Plane
end Fourier
end SparseCounting
