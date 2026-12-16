import SparseCounting.WideCycloTensor

/-!
# Simultaneous cost certificates for a matrix and its transpose

All vectors are unrestricted. The distinguished wire z may be the
cyclotomic root. The closure rules include multiplying columns by
variable weights, restricting to an embedded set of labels, and stacking
all parameter choices over the same input.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Cyclo

variable {A I J D : Type*} [CommRing A] [Fintype I] [Fintype J] [Fintype D]
  {z : A} {K : I → J → A} {c d L κ : ℕ}

def applyMat (K : I → J → A) (x : J → A) (i : I) := ∑ j, K i j * x j

def applyLinear (K : I → J → A) : (J → A) →ₗ[A] (I → A) where
  toFun := applyMat K
  map_add' x y := by
    funext i
    simp only [applyMat, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a x := by
    funext i
    simp only [applyMat, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- A common upper bound for either direction of a matrix. -/
structure BiCost (z : A) (K : I → J → A) (d : ℕ) : Prop where
  push : ∀ {S : Set A}, Ready S z → ∀ x : J → A, (∀ j, Ready S (x j)) →
    Builds S (Set.range (applyMat K x)) d
  pull : ∀ {S : Set A}, Ready S z → ∀ y : I → A, (∀ i, Ready S (y i)) →
    Builds S (Set.range (applyMat (fun j i ↦ K i j) y)) d

namespace BiCost

theorem weaken (h : BiCost z K c) (hc : c ≤ d) : BiCost z K d :=
  ⟨fun hz x hx ↦ (h.push hz x hx).weaken hc, fun hz y hy ↦ (h.pull hz y hy).weaken hc⟩

theorem transpose (h : BiCost z K c) : BiCost z (fun j i ↦ K i j) c := ⟨h.pull, h.push⟩

theorem axes (F : Axes κ I J A) (hI : Fintype.card I ≤ L) (hJ : Fintype.card J ≤ L)
    (hF : ∀ {S : Set A}, Ready S z → ∀ r i j, Builds S {F r i j} c) :
    BiCost z (matrix F) (axisCost κ L c) :=
  ⟨fun hz x hx ↦ act_build F hI hJ (hF hz) x hx,
    fun hz x hx ↦ transpose_build F hI hJ (hF hz) x hx⟩

private theorem diag {S : Set A} {w : J → A} (hw : ∀ j, Builds S {w j} d)
    (x : J → A) (hx : ∀ j, Ready S (x j)) :
    Builds S (Set.range (fun j ↦ w j * x j)) (Fintype.card J * (d+1)) :=
  Builds.table _ fun j ↦ build_mul (hw j) (Builds.single (n := 0) (hx j))

/-- Scale columns before applying K and after applying its transpose. -/
theorem columns (h : BiCost z K c) (w : J → A)
    (hw : ∀ {S : Set A}, Ready S z → ∀ j, Builds S {w j} d) :
    BiCost z (fun i j ↦ w j * K i j) (c + Fintype.card J * (d+1)) := by
  constructor
  · intro S hz x hx
    have he : applyMat (fun i j ↦ w j * K i j) x =
        applyMat K (fun j ↦ w j * x j) := by
      funext i
      exact sum_congr rfl fun j _ ↦ by ring
    rw [he, add_comm]
    refine (diag (hw hz) x hx).keep.chain (h.push ?_ _ ?_)
    · exact hz.lift (fun _ ha ↦ .inl (.inl ha))
    · exact fun j ↦ .inl (.inr ⟨j, rfl⟩)
  · intro S hz y hy
    let x := applyMat (fun j i ↦ K i j) y
    have he : applyMat (fun j i ↦ w j * K i j) y = (fun j ↦ w j * x j) := by
      funext j
      simp only [x, applyMat, mul_assoc, mul_sum]
    rw [he]
    refine (h.pull hz y hy).keep.chain (diag (hw ?_) x ?_)
    · exact hz.lift (fun _ ha ↦ .inl (.inl ha))
    · exact fun j ↦ .inl (.inr ⟨j, rfl⟩)

/-- Unused labels are zero on input and omitted on output. -/
theorem restrict (h : BiCost z K c) (e : D ↪ J) :
    BiCost z (fun i j ↦ K i (e j)) c := by
  constructor
  · intro S hz x hx
    let x' := Function.extend e x (fun _ ↦ 0)
    have he : applyMat (fun i j ↦ K i (e j)) x = applyMat K x' := by
      funext i
      refine Fintype.sum_of_injective e e.injective _ _ (fun j hj ↦ ?_) (fun a ↦ ?_)
      · simp only [x', Function.extend_apply' _ _ j hj, mul_zero]
      · simp only [x', e.injective.extend_apply]
    rw [he]
    refine h.push hz x' fun j ↦ ?_
    by_cases hj : j ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hj
      simpa only [x', e.injective.extend_apply] using hx a
    · simp only [x', Function.extend_apply' _ _ j hj]
      exact .zero
  · intro S hz y hy
    refine (h.pull hz y hy).read ?_
    rintro _ ⟨j, rfl⟩
    exact .inl ⟨e j, rfl⟩

/-- Run all choices independently. For the transpose, sum their contributions. -/
theorem stack (F : D → I → J → A) (h : ∀ a, BiCost z (F a) c) :
    BiCost z (fun (p : D × I) j ↦ F p.1 p.2 j)
      (Fintype.card D * c + Fintype.card J * Fintype.card D) := by
  constructor
  · intro S hz x hx
    have hc := Builds.batch (fun a ↦ Set.range (applyMat (F a) x)) (fun a ↦ (h a).push hz x hx)
    refine (hc.weaken (Nat.le_add_right _ _)).read ?_
    rintro _ ⟨⟨a, i⟩, rfl⟩
    exact .inl (Set.mem_iUnion.mpr ⟨a, i, rfl⟩)
  · intro S hz y hy
    let v (a : D) := applyMat (fun j i ↦ F a i j) (fun i ↦ y (a,i))
    have hc := Builds.batch (fun a ↦ Set.range (v a))
      (fun a ↦ (h a).pull hz _ (fun _ ↦ hy _))
    refine hc.chain (Builds.table _ (fun j ↦ ?_))
    unfold applyMat
    rw [Fintype.sum_prod_type]
    have hr (a : D) : Ready (⋃ b, Set.range (v b)) (v a j) :=
      .inl (Set.mem_iUnion.mpr ⟨a, j, rfl⟩)
    simpa only [Nat.zero_add, mul_one, v, applyMat] using
      Builds.sum (fun a ↦ v a j) (fun a ↦ Builds.single (n := 0) (hr a))

end BiCost
end SparseCounting.Wide.Cyclo
