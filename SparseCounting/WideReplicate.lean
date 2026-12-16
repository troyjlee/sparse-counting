import SparseCounting.WideRelabel

/-!
# Applying the same restriction to independent groups
-/

noncomputable section
namespace SparseCounting.Wide.Axis
variable {B : Type*} [CommRing B] {C : Set B} {g : B}
  {ι κ τ : Type} {a b d n m w P : ℕ}

def part (x : Plane B (ι × τ) n m) (t : τ) : Plane B ι n m := fun i ↦ x (i,t)

def group (τ : Type) (A : Plane B ι n m → Plane B κ a b) (x : Plane B (ι × τ) n m) :
    Plane B (κ × τ) a b := fun i ↦ A (part x i.2) i.1

def groupLinear (τ : Type) (A : Plane B ι n m →ₗ[B] Plane B κ a b) :
    Plane B (ι × τ) n m →ₗ[B] Plane B (κ × τ) a b where
  toFun := group τ A
  map_add' x y := by
    funext i
    change A (part x i.2 + part y i.2) i.1 = _
    rw [map_add]
    rfl
  map_smul' z x := by
    funext i
    change A (z • part x i.2) i.1 = _
    rw [map_smul]
    rfl

theorem Cost.grouped {c : ℕ} {A : Plane B ι n m → Plane B κ a b} (h : Cost C A c)
    (τ : Type) [Fintype τ] : Cost C (group τ A) (Fintype.card τ*c) := by
  intro S x hs hx
  have hh (t : τ) : Builds S (wires (A (part x t))) c := by
    refine h S _ hs ?_
    rintro _ ⟨⟨i,j,k⟩,rfl⟩
    exact hx _ (has x (i,t) j k)
  refine (Builds.batch _ hh).read ?_
  rintro _ ⟨⟨⟨i,t⟩,j,k⟩,rfl⟩
  exact .inl (Set.mem_iUnion.mpr ⟨t,has _ i j k⟩)

variable [Fintype ι] [Fintype κ]
theorem group_fit (τ : Type) [Fintype τ]
    (h : Fintype.card ι*n*m ≤ Fintype.card κ*a*b) :
    Fintype.card (ι × τ)*n*m ≤ Fintype.card (κ × τ)*a*b := by
  rw [Fintype.card_prod,Fintype.card_prod]
  convert Nat.mul_le_mul_left (Fintype.card τ) h using 1 <;> ring

def Scheme.groups (U : Scheme C ι κ a b d n m w g P) (τ : Type) [Fintype τ] :
    Scheme C (ι × τ) (κ × τ) a b d n m w g P where
  left := group τ U.left
  right := group τ U.right
  post := groupLinear τ U.post
  correct x y := by
    funext i
    exact congrFun (U.correct (part x i.2) (part y i.2)) i.1
  costA := (U.costA.grouped τ).weaken (le_of_eq (by rw [Fintype.card_prod];ring))
  costB := (U.costB.grouped τ).weaken (le_of_eq (by rw [Fintype.card_prod];ring))
  costZ := (U.costZ.grouped τ).weaken (le_of_eq (by rw [Fintype.card_prod];ring))
  fitA := group_fit τ U.fitA
  fitB := group_fit τ U.fitB
  fitZ := group_fit τ U.fitZ

end SparseCounting.Wide.Axis
