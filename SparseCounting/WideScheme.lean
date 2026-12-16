import SparseCounting.WideGrow

/-!
# Scaled matrix reductions with separate leg costs

Each map is charged against the corresponding source leg length.
The distinction matters before symmetrization, when the two outside
lengths can be very different.
-/

noncomputable section
namespace SparseCounting.Wide.Axis

variable {B : Type*} [CommRing B] {C : Set B} {g g' : B}
  {ι κ τ : Type} {a b d n m w p r t c c' : ℕ}

theorem Cost.weaken {A : Plane B ι n m → Plane B κ a b} (h : Cost C A c)
    (hc : c ≤ c') : Cost C A c' :=
  fun S x hs hx ↦ (h S x hs hx).weaken hc

theorem Cost.thenMap {A : Plane B ι n m → Plane B κ a b}
    {D : Plane B κ a b → Plane B τ p r} (h : Cost C A c) (h' : Cost C D c') :
    Cost C (fun x ↦ D (A x)) (c+c') := by
  intro S x hs hx
  refine (h S x hs hx).keep.chain (h' _ _ (hs.trans Set.subset_union_left) ?_)
  exact fun _ hi ↦ .inl (.inr hi)

structure Scheme (C : Set B) (ι κ : Type) [Fintype ι] [Fintype κ]
    (a b d n m w : ℕ) (g : B) (P : ℕ) where
  left : Plane B ι n m → Plane B κ a b
  right : Plane B ι m w → Plane B κ b d
  post : Plane B κ a d →ₗ[B] Plane B ι n w
  correct : ∀ x y, post (mul (left x) (right y)) = g • mul x y
  costA : Cost C left (Fintype.card κ*a*b*P)
  costB : Cost C right (Fintype.card κ*b*d*P)
  costZ : Cost C post (Fintype.card κ*a*d*P)
  fitA : Fintype.card ι*n*m ≤ Fintype.card κ*a*b
  fitB : Fintype.card ι*m*w ≤ Fintype.card κ*b*d
  fitZ : Fintype.card ι*n*w ≤ Fintype.card κ*a*d

variable [Fintype ι] [Fintype κ] [Fintype τ]
  {P Q : ℕ} (U : Scheme C ι κ a b d n m w g P)

def Scheme.comp (V : Scheme C κ τ p r t a b d g' Q) :
    Scheme C ι τ p r t n m w (g'*g) (P+Q) where
  left x := V.left (U.left x)
  right y := V.right (U.right y)
  post := U.post.comp V.post
  correct x y := by
    rw [LinearMap.comp_apply,V.correct,map_smul,U.correct,smul_smul]
  costA := (U.costA.thenMap V.costA).weaken (by
    rw [mul_add]; exact Nat.add_le_add (Nat.mul_le_mul_right P V.fitA) le_rfl)
  costB := (U.costB.thenMap V.costB).weaken (by
    rw [mul_add]; exact Nat.add_le_add (Nat.mul_le_mul_right P V.fitB) le_rfl)
  costZ := (V.costZ.thenMap U.costZ).weaken (by
    rw [mul_add,add_comm]; exact Nat.add_le_add (Nat.mul_le_mul_right P V.fitZ) le_rfl)
  fitA := U.fitA.trans V.fitA
  fitB := U.fitB.trans V.fitB
  fitZ := U.fitZ.trans V.fitZ

theorem fit_ax {i j : ℕ} (h : i*n*m ≤ j*a*b) (p r : ℕ) :
    i*(n*p)*(m*r) ≤ j*(a*p)*(b*r) := by
  rw [show i*(n*p)*(m*r) = i*n*m*(p*r) by ring,
    show j*(a*p)*(b*r) = j*a*b*(p*r) by ring]
  exact Nat.mul_le_mul_right _ h

def Scheme.axes (p r t : ℕ) :
    Scheme C ι κ (a*p) (b*r) (d*t) (n*p) (m*r) (w*t) g P where
  left := along p r U.left
  right := along r t U.right
  post := alongLinear p t U.post
  correct x y := by
    refine by_slices (fun i j ↦ ?_)
    change slice (along p t U.post _) i j = _
    rw [sliced_along,slice_mul,map_sum,slice_smul,slice_mul]
    simp_rw [sliced_along,U.correct]
    rw [Finset.smul_sum]
  costA := (U.costA.along p r).weaken (le_of_eq (by ring))
  costB := (U.costB.along r t).weaken (le_of_eq (by ring))
  costZ := (U.costZ.along p t).weaken (le_of_eq (by ring))
  fitA := fit_ax U.fitA p r
  fitB := fit_ax U.fitB r t
  fitZ := fit_ax U.fitZ p t

def Scheme.bound (hn : b ≤ a) (hd : b ≤ d) :
    Restriction C ι κ a b d n m w g (Fintype.card κ*a*d*P) where
  left := U.left
  right := U.right
  post := U.post
  correct := U.correct
  costA := U.costA.weaken (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd))
  costB := U.costB.weaken (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)))
  costZ := U.costZ

end SparseCounting.Wide.Axis
