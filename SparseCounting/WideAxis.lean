import SparseCounting.WideRecursion

/-!
# Tensoring a batch reduction with extra matrix axes

A plane is a family of matrices. Split off one row and column axis,
apply a map on all old coordinates, and put the axes back.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Axis
abbrev Plane (B : Type*) (ι : Type) (n m : ℕ) := ι → Left B n m
variable {B : Type*} {ι κ : Type} {n m w n' m' p r t c : ℕ}

def wires (x : Plane B ι n m) : Set B :=
  Set.range fun i : ι × Fin n × Fin m ↦ x i.1 i.2.1 i.2.2

theorem has (x : Plane B ι n m) (i : ι) (a : Fin n) (b : Fin m) :
    x i a b ∈ wires x := ⟨(i,a,b),rfl⟩

def slice (x : Plane B ι (n*p) (m*r)) (a : Fin p) (b : Fin r) : Plane B ι n m :=
  fun i ↦ Matrix.of fun j k ↦ x i (finProdFinEquiv (j,a)) (finProdFinEquiv (k,b))

def assemble (x : Fin p → Fin r → Plane B ι n m) : Plane B ι (n*p) (m*r) :=
  fun i ↦ Matrix.of fun j k ↦
    let u := finProdFinEquiv.symm j
    let v := finProdFinEquiv.symm k
    x u.2 v.2 i u.1 v.1

def along (p r : ℕ) (A : Plane B ι n m → Plane B κ n' m')
    (x : Plane B ι (n*p) (m*r)) : Plane B κ (n'*p) (m'*r) :=
  assemble fun a b ↦ A (slice x a b)

theorem sliced (x : Fin p → Fin r → Plane B ι n m) (a : Fin p) (b : Fin r) :
    slice (assemble x) a b = x a b := by
  funext i
  ext j k
  simp only [slice,assemble,Matrix.of_apply,Equiv.symm_apply_apply]

theorem sliced_along (A : Plane B ι n m → Plane B κ n' m')
    (x : Plane B ι (n*p) (m*r)) (a : Fin p) (b : Fin r) :
    slice (along p r A x) a b = A (slice x a b) := sliced _ _ _

theorem by_slices {x y : Plane B ι (n*p) (m*r)}
    (h : ∀ a b, slice x a b = slice y a b) : x = y := by
  funext i
  ext j k
  obtain ⟨⟨j,a⟩,rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨k,b⟩,rfl⟩ := finProdFinEquiv.surjective k
  exact congrArg (fun z : Plane B ι n m ↦ z i j k) (h a b)

variable [CommRing B]

def mul (x : Plane B ι n m) (y : Plane B ι m w) : Plane B ι n w :=
  fun i ↦ x i * y i

theorem slice_mul (x : Plane B ι (n*p) (m*r)) (y : Plane B ι (m*r) (w*t))
    (a : Fin p) (b : Fin t) :
    slice (mul x y) a b = ∑ i : Fin r, mul (slice x a i) (slice y i b) := by
  funext i
  ext j k
  simp only [slice,mul,Matrix.of_apply,Matrix.mul_apply,Finset.sum_apply,Matrix.sum_apply]
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type,sum_comm]

theorem slice_smul (x : Plane B ι (n*p) (m*r)) (a : Fin p) (b : Fin r) (z : B) :
    slice (z • x) a b = z • slice x a b := by
  funext i
  ext j k
  rfl

def Cost (C : Set B) (A : Plane B ι n m → Plane B κ n' m') (c : ℕ) :=
  ∀ (S : Set B) (x : Plane B ι n m), C ⊆ S → Supplies S (wires x) →
    Builds S (wires (A x)) c

variable {C : Set B}
theorem Cost.along {A : Plane B ι n m → Plane B κ n' m'}
    (h : Cost C A c) (p r : ℕ) : Cost C (Axis.along p r A) (p*r*c) := by
  intro S x hs hx
  have ht (ab : Fin p × Fin r) : Builds S (wires (A (slice x ab.1 ab.2))) c := by
    refine h _ _ hs ?_
    rintro _ ⟨⟨i,j,k⟩,rfl⟩
    exact hx _ (has x _ _ _)
  have hb := Builds.batch _ ht
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hb
  refine hb.read ?_
  rintro _ ⟨⟨i,j,k⟩,rfl⟩
  obtain ⟨⟨j,a⟩,rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨k,b⟩,rfl⟩ := finProdFinEquiv.surjective k
  refine .inl (Set.mem_iUnion.mpr ⟨(a,b),⟨(i,j,k),?_⟩⟩)
  simp only [Axis.along,assemble,Matrix.of_apply,Equiv.symm_apply_apply]

end SparseCounting.Wide.Axis
