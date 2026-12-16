import SparseCounting.WideScheme

/-!
# Permuting matrices and exchanging the two inputs
-/

noncomputable section
namespace SparseCounting.Wide.Axis
variable {B : Type*} [CommRing B] {C : Set B} {g : B}
  {ι κ τ : Type} {a b d n m w P : ℕ}

def index (h : κ ≃ ι) (e : Fin a ≃ Fin n) (f : Fin b ≃ Fin m) :
    Plane B ι n m →ₗ[B] Plane B κ a b where
  toFun x i := Matrix.of fun j k ↦ x (h i) (e j) (f k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem index_apply (h : κ ≃ ι) (e : Fin a ≃ Fin n) (f : Fin b ≃ Fin m)
    (x : Plane B ι n m) (i j k) :
    index h e f x i j k = x (h i) (e j) (f k) := rfl

theorem index_cost (h : κ ≃ ι) (e : Fin a ≃ Fin n) (f : Fin b ≃ Fin m) :
    Cost C (index h e f) P := by
  intro S x _ hx
  apply Builds.wire
  rintro _ ⟨⟨i,j,k⟩,rfl⟩
  exact hx _ (has x _ _ _)

theorem index_mul (h : κ ≃ ι) (e : Fin a ≃ Fin n) (f : Fin b ≃ Fin m)
    (u : Fin d ≃ Fin w) (x : Plane B ι n m) (y : Plane B ι m w) :
    mul (index h e f x) (index h f u y) = index h e u (mul x y) := by
  funext i
  ext j k
  simp only [mul,index_apply,Matrix.mul_apply]
  exact Equiv.sum_comp f (fun l ↦ x (h i) (e j) l * y (h i) l (u k))

theorem index_cancel (h : κ ≃ ι) (e : Fin a ≃ Fin n) (f : Fin b ≃ Fin m)
    (x : Plane B ι n m) : index h.symm e.symm f.symm (index h e f x) = x := by
  funext i
  ext j k
  simp only [index_apply,Equiv.apply_symm_apply]

def tr : Plane B ι a b →ₗ[B] Plane B ι b a where
  toFun x i := (x i).transpose
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tr_cost : Cost C (tr (ι := ι) (a := a) (b := b)) P := by
  intro S x _ hx
  apply Builds.wire
  rintro _ ⟨⟨i,j,k⟩,rfl⟩
  exact hx _ (has x i k j)

theorem tr_mul (x : Plane B ι n m) (y : Plane B ι m w) :
    tr (mul x y) = mul (tr y) (tr x) := by
  funext i
  exact Matrix.transpose_mul _ _

theorem tr_tr (x : Plane B ι n m) : tr (tr x) = x := rfl

variable [Fintype ι] [Fintype κ]

theorem same {ι κ : Type} [Fintype ι] [Fintype κ] (h : κ ≃ ι)
    (e : Fin a ≃ Fin n) (f : Fin b ≃ Fin m) :
    Fintype.card ι*n*m ≤ Fintype.card κ*a*b := by
  have he : a = n := by simpa using Fintype.card_congr e
  have hf : b = m := by simpa using Fintype.card_congr f
  rw [Fintype.card_congr h,he,hf]

def permute (C : Set B) (h : κ ≃ ι) (e : Fin a ≃ Fin n) (f : Fin b ≃ Fin m)
    (u : Fin d ≃ Fin w) : Scheme C ι κ a b d n m w 1 0 where
  left := index h e f
  right := index h f u
  post := index h.symm e.symm u.symm
  correct x y := by rw [index_mul,index_cancel,one_smul]
  costA := index_cost _ _ _
  costB := index_cost _ _ _
  costZ := index_cost _ _ _
  fitA := same h e f
  fitB := same h f u
  fitZ := same h e u

def Scheme.swap (U : Scheme C ι κ a b d n m w g P) :
    Scheme C ι κ d b a w m n g P where
  left x := tr (U.right (tr x))
  right y := tr (U.left (tr y))
  post := tr.comp (U.post.comp tr)
  correct x y := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← tr_mul,tr_tr,U.correct,map_smul,
      ← tr_mul,tr_tr]
  costA := ((tr_cost (P := 0) |>.thenMap U.costB).thenMap (tr_cost (P := 0))).weaken
    (le_of_eq (by ring))
  costB := ((tr_cost (P := 0) |>.thenMap U.costA).thenMap (tr_cost (P := 0))).weaken
    (le_of_eq (by ring))
  costZ := ((tr_cost (P := 0) |>.thenMap U.costZ).thenMap (tr_cost (P := 0))).weaken
    (le_of_eq (by ring))
  fitA := by rw [mul_right_comm,mul_right_comm (Fintype.card κ)]; exact U.fitB
  fitB := by rw [mul_right_comm,mul_right_comm (Fintype.card κ)]; exact U.fitA
  fitZ := by rw [mul_right_comm,mul_right_comm (Fintype.card κ)]; exact U.fitZ

end SparseCounting.Wide.Axis
