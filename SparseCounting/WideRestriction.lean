import SparseCounting.WideAxis

/-!
# One scaled restriction suffices for every recursive depth

The maps have ordinary, unamplified dimensions. The multiplication
identity is imposed only on the original two input planes. Tensoring
with the remaining axes follows from linearity of the output map.
-/

noncomputable section
namespace SparseCounting.Wide.Axis

variable {B : Type*} [CommRing B] {ι κ : Type} {a b d n m w p r t c : ℕ}
  {g : B} {C : Set B}

structure Restriction (C : Set B) (ι κ : Type) (a b d n m w : ℕ) (g : B) (c : ℕ) where
  left : Plane B ι n m → Plane B κ a b
  right : Plane B ι m w → Plane B κ b d
  post : Plane B κ a d →ₗ[B] Plane B ι n w
  correct : ∀ x y, post (mul (left x) (right y)) = g • mul x y
  costA : Cost C left c
  costB : Cost C right c
  costZ : Cost C post c

variable (U : Restriction C ι κ a b d n m w g c)

theorem Restriction.amplify (x : Plane B ι (n*p) (m*r))
    (y : Plane B ι (m*r) (w*t)) (z : B) :
    along p t U.post (z • mul (along p r U.left x) (along r t U.right y)) =
      (g*z) • mul x y := by
  refine by_slices (fun i j ↦ ?_)
  rw [sliced_along,slice_smul,slice_mul,map_smul,map_sum,slice_smul,slice_mul]
  simp_rw [sliced_along,U.correct]
  rw [← Finset.smul_sum,smul_smul,mul_comm]

theorem Restriction.transform (x : Plane B ι (n*p) (m*r))
    (y : Plane B ι (m*r) (w*t)) {S : Set B} (hs : C ⊆ S)
    (hx : Supplies S (wires x)) (hy : Supplies S (wires y)) :
    Builds S (S ∪ (wires (along p r U.left x) ∪ wires (along r t U.right y)))
      (p*r*c+r*t*c) :=
  ((U.costA.along p r S x hs hx).join (U.costB.along r t S y hs hy)).keep

variable {h ρ : ℕ}

theorem recover (U : Restriction C (Fin h) (Fin ρ × Fin h) a b a n m n g c)
    (x : Plane B (Fin h) (n*p) (m*r)) (y : Plane B (Fin h) (m*r) (n*p))
    {T : Set B} (hc : C ⊆ T) (z : B) :
    Builds (T ∪ ⋃ i : Fin ρ, outputs z
      (fun j ↦ along p r U.left x (i,j)) (fun j ↦ along r p U.right y (i,j)))
      (outputs (g*z) x y) (p*p*c) := by
  let A := along p r U.left x
  let D := along r p U.right y
  let S := T ∪ ⋃ i : Fin ρ, outputs z (fun j ↦ A (i,j)) (fun j ↦ D (i,j))
  have ht : Supplies S (wires (z • mul A D)) := by
    rintro _ ⟨⟨⟨i,j⟩,u,v⟩,rfl⟩
    exact .inl (.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,⟨(u,v),rfl⟩⟩⟩))
  have hy := U.costZ.along p p S _ (hc.trans Set.subset_union_left) ht
  dsimp only [A,D] at hy
  rw [U.amplify] at hy
  refine hy.read ?_
  intro u hu
  obtain ⟨i,⟨⟨j,k⟩,rfl⟩⟩ := Set.mem_iUnion.mp hu
  exact .inl ⟨(i,j,k),rfl⟩

end SparseCounting.Wide.Axis
