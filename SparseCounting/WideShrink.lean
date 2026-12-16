import SparseCounting.WideAmplify

/-!
# Restricting the target and enlarging the source batch

Both operations require only rewiring and padding by zero.
-/

noncomputable section
namespace SparseCounting.Wide.Axis
variable {B : Type*} [CommRing B] {C : Set B} {g : B}
  {ι κ τ : Type} {a b d n m w n' m' w' c : ℕ}

def pad (e : Fin n' ↪ Fin n) (u : Fin m' ↪ Fin m)
    (x : Plane B ι n' m') : Plane B ι n m :=
  fun i ↦ Matrix.of fun j k ↦ Short.pad u (fun l ↦ Short.pad e (fun r ↦ x i r l) j) k

def crop (e : Fin n' ↪ Fin n) (u : Fin m' ↪ Fin m) :
    Plane B ι n m →ₗ[B] Plane B ι n' m' where
  toFun x := fun i ↦ Matrix.of fun j k ↦ x i (e j) (u k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pad_ready (e : Fin n' ↪ Fin n) (u : Fin m' ↪ Fin m)
    {S : Set B} {x : Plane B ι n' m'} (hx : Supplies S (wires x)) :
    Supplies S (wires (pad e u x)) := by
  rintro _ ⟨⟨i,j,k⟩,rfl⟩
  exact Base.pad_ready u _ (fun l ↦ Base.pad_ready e _ (fun r ↦ hx _ (has x i r l)) j) k

theorem crop_mul (e : Fin n' ↪ Fin n) (u : Fin m' ↪ Fin m) (v : Fin w' ↪ Fin w)
    (x : Plane B ι n' m') (y : Plane B ι m' w') :
    crop e v (mul (pad e u x) (pad u v y)) = mul x y := by
  funext i
  ext j k
  change (pad e u x i * pad u v y i) (e j) (v k) = (x i * y i) j k
  simp only [pad,Matrix.mul_apply,Matrix.of_apply]
  simp only [Short.pad,e.injective.extend_apply,v.injective.extend_apply]
  apply Short.padded_dot

def Restriction.shrink (U : Restriction C ι κ a b d n m w g c)
    (e : Fin n' ↪ Fin n) (u : Fin m' ↪ Fin m) (v : Fin w' ↪ Fin w) :
    Restriction C ι κ a b d n' m' w' g c where
  left x := U.left (pad e u x)
  right y := U.right (pad u v y)
  post := (crop e v).comp U.post
  correct x y := by
    rw [LinearMap.comp_apply,U.correct,map_smul,crop_mul]
  costA S _ hs hx := U.costA S _ hs (pad_ready _ _ hx)
  costB S _ hs hy := U.costB S _ hs (pad_ready _ _ hy)
  costZ S z hs hz := by
    refine (U.costZ S z hs hz).read ?_
    rintro _ ⟨⟨i,j,k⟩,rfl⟩
    exact .inl (has _ i (e j) (v k))

def remap (f : τ → κ) : Plane B κ n m →ₗ[B] Plane B τ n m where
  toFun x i := x (f i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem remap_ready (f : τ → κ) (x : Plane B κ n m) :
    Supplies (wires x) (wires (remap f x)) := by
  rintro _ ⟨⟨i,j,k⟩,rfl⟩
  exact .inl (has _ (f i) j k)

/-- Extra source copies may repeat any existing source product. -/
def Restriction.copies [Nonempty κ] (U : Restriction C ι κ a b d n m w g c)
    (e : κ ↪ τ) : Restriction C ι τ a b d n m w g c where
  left x := remap (Function.invFun e) (U.left x)
  right y := remap (Function.invFun e) (U.right y)
  post := U.post.comp (remap e)
  correct x y := by
    rw [LinearMap.comp_apply,← U.correct x y]
    congr 1
    funext i
    change U.left x (Function.invFun e (e i)) * U.right y (Function.invFun e (e i)) = _
    rw [Function.leftInverse_invFun e.injective i]
    rfl
  costA S x hs hx := (U.costA S x hs hx).read (remap_ready _ _)
  costB S y hs hy := (U.costB S y hs hy).read (remap_ready _ _)
  costZ S z hs hz := U.costZ S (remap e z) hs (hz.trans (remap_ready e z))

end SparseCounting.Wide.Axis
