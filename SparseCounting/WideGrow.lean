import SparseCounting.WideShrink

/-!
# Outer widening of a scaled restriction

Run an unchanged linear map on each pair of outside block indices.
The cost grows by at most the square of the widening factor.
-/

noncomputable section
namespace SparseCounting.Wide.Axis

variable {B : Type*} [CommRing B] {C : Set B} {g : B}
  {ι κ τ : Type} {a b d n m w c c' P S u v : ℕ}

def alongLinear (p r : ℕ) (A : Plane B ι n m →ₗ[B] Plane B κ a b) :
    Plane B ι (n*p) (m*r) →ₗ[B] Plane B κ (a*p) (b*r) where
  toFun := along p r A
  map_add' x y := by
    refine by_slices (fun i j ↦ ?_)
    change slice (along p r A (x+y)) i j =
      slice (along p r A x) i j + slice (along p r A y) i j
    rw [sliced_along,sliced_along,sliced_along,← map_add]
    rfl
  map_smul' z x := by
    refine by_slices (fun i j ↦ ?_)
    change slice (along p r A (z • x)) i j = z • slice (along p r A x) i j
    rw [sliced_along,sliced_along,slice_smul,map_smul]

def Restriction.weaken (U : Restriction C ι κ a b d n m w g c) (hc : c ≤ c') :
    Restriction C ι κ a b d n m w g c' where
  left := U.left
  right := U.right
  post := U.post
  correct := U.correct
  costA S x hs hx := (U.costA S x hs hx).weaken hc
  costB S y hs hy := (U.costB S y hs hy).weaken hc
  costZ S z hs hz := (U.costZ S z hs hz).weaken hc

def Restriction.widen (U : Restriction C ι κ a b d n m w g c) (p : ℕ) :
    Restriction C ι κ (a*p) (b*1) (d*p) (n*p) (m*1) (w*p) g (p^2*c) where
  left := along p 1 U.left
  right := along 1 p U.right
  post := alongLinear p p U.post
  correct x y := by
    have h := U.amplify x y 1
    rw [one_smul,mul_one g] at h
    exact h
  costA S x hs hx := (U.costA.along p 1 S x hs hx).weaken
    (Nat.mul_le_mul_right _ (by rw [mul_one]; exact Nat.le_self_pow (by decide) p))
  costB S y hs hy := (U.costB.along 1 p S y hs hy).weaken
    (Nat.mul_le_mul_right _ (by rw [one_mul]; exact Nat.le_self_pow (by decide) p))
  costZ S z hs hz := by
    rw [sq]
    exact U.costZ.along p p S z hs hz

/-- Shrink the requested product, add any unused source copies, and
widen both outside legs to a common multiple. -/
def Restriction.enlarge [Nonempty κ] (U : Restriction C ι κ a b a n m n g c)
    (e : κ ↪ τ) (hd : a ∣ S) (hf : a*u ≤ n) (hj : b*v ≤ m) (hc : c ≤ a^2*P) :
    Restriction C ι τ S b S (S*u) (b*v) (S*u) g (S^2*P) := by
  let t := S/a
  have ht : a*t = S := Nat.mul_div_cancel' hd
  let A := ((U.shrink (Fin.castLEEmb hf) (Fin.castLEEmb hj) (Fin.castLEEmb hf)).copies e).widen t
  have h : t^2*c ≤ S^2*P := by
    refine (Nat.mul_le_mul_left _ hc).trans_eq ?_
    rw [← ht]
    ring
  have hh : a*u*t = S*u := by rw [mul_right_comm,ht]
  simpa only [ht,hh,mul_one] using A.weaken h

end SparseCounting.Wide.Axis
