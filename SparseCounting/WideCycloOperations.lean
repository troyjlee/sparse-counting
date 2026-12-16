import SparseCounting.WideCycloBiCost

/-!
# Composition and products of bidirectional transform certificates

In the product lemma each transform can depend on the other coordinate.
One pass is indexed by the first input coordinate and the next by the
second output coordinate. The transposed algorithm uses the reverse order.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Cyclo

variable {A I J D E : Type*} [CommRing A] [Fintype I] [Fintype J] [Fintype D] [Fintype E]
  {z : A} {K : I → J → A} {F : J → D → A} {c d : ℕ}

omit [Fintype I] in
theorem applyMat_comp (K : I → J → A) (F : J → D → A) (x : D → A) :
    applyMat (fun i k ↦ ∑ j, K i j * F j k) x = applyMat K (applyMat F x) := by
  funext i
  simp only [applyMat, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

namespace BiCost

theorem reindex (h : BiCost z K c) (a : D ↪ I) (b : E ↪ J) :
    BiCost z (fun i j ↦ K (a i) (b j)) c :=
  (h.transpose.restrict a).transpose.restrict b

theorem identity (z : A) (I : Type*) [Fintype I] [DecidableEq I] :
    BiCost z (fun i j : I ↦ if i = j then (1 : A) else 0) 0 := by
  constructor <;> intro S hz x hx <;> apply Builds.wire <;> rintro _ ⟨i, rfl⟩ <;>
    simpa [applyMat] using hx i

theorem comp (hK : BiCost z K c) (hF : BiCost z F d) :
    BiCost z (fun i k ↦ ∑ j, K i j * F j k) (c+d) := by
  constructor
  · intro S hz x hx
    rw [applyMat_comp, add_comm]
    refine (hF.push hz x hx).keep.chain (hK.push ?_ _ ?_)
    · exact hz.lift (fun _ h ↦ .inl (.inl h))
    · exact fun j ↦ .inl (.inr ⟨j, rfl⟩)
  · intro S hz y hy
    have he : (fun k i ↦ ∑ j, K i j * F j k) =
        (fun k i ↦ ∑ j, F j k * K i j) := by
      funext k i
      exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [he, applyMat_comp (fun k j ↦ F j k) (fun j i ↦ K i j)]
    refine (hK.pull hz y hy).keep.chain (hF.pull ?_ _ ?_)
    · exact hz.lift (fun _ h ↦ .inl (.inl h))
    · exact fun j ↦ .inl (.inr ⟨j, rfl⟩)

/-- The second-coordinate kernel can depend on the first input index.
The first-coordinate kernel can depend on the second output index. -/
theorem mix (K : D → I → J → A) (F : J → D → E → A)
    (hK : ∀ a, BiCost z (K a) c) (hF : ∀ j, BiCost z (F j) d) :
    BiCost z (fun (i : I × D) (j : J × E) ↦ K i.2 i.1 j.1 * F j.1 i.2 j.2)
      (Fintype.card J * d + Fintype.card D * c) := by
  constructor
  · intro S hz x hx
    let y (j : J) := applyMat (F j) (fun e ↦ x (j,e))
    let u (a : D) := applyMat (K a) (fun j ↦ y j a)
    have h₁ := Builds.batch (fun j ↦ Set.range (y j)) (fun j ↦ (hF j).push hz _ (fun _ ↦ hx _))
    let T := S ∪ ⋃ j, Set.range (y j)
    have ht : Ready T z := hz.lift (fun _ h ↦ .inl (.inl h))
    have hy (a : D) (j : J) : Ready T (y j a) := .inl (.inr (Set.mem_iUnion.mpr ⟨j,a,rfl⟩))
    have h₂ := Builds.batch (fun a ↦ Set.range (u a)) (fun a ↦ (hK a).push ht _ (hy a))
    refine (h₁.keep.chain h₂).read ?_
    rintro _ ⟨⟨i,a⟩,rfl⟩
    refine .inl (Set.mem_iUnion.mpr ⟨a, i, ?_⟩)
    simp only [u, y, applyMat, Fintype.sum_prod_type, mul_sum, mul_assoc]
  · intro S hz x hx
    let y (a : D) := applyMat (fun j i ↦ K a i j) (fun i ↦ x (i,a))
    let u (j : J) := applyMat (fun e a ↦ F j a e) (fun a ↦ y a j)
    have h₁ := Builds.batch (fun a ↦ Set.range (y a)) (fun a ↦ (hK a).pull hz _ (fun _ ↦ hx _))
    let T := S ∪ ⋃ a, Set.range (y a)
    have ht : Ready T z := hz.lift (fun _ h ↦ .inl (.inl h))
    have hy (j : J) (a : D) : Ready T (y a j) := .inl (.inr (Set.mem_iUnion.mpr ⟨a,j,rfl⟩))
    have h₂ := Builds.batch (fun j ↦ Set.range (u j)) (fun j ↦ (hF j).pull ht _ (hy j))
    rw [add_comm]
    refine (h₁.keep.chain h₂).read ?_
    rintro _ ⟨⟨j,e⟩,rfl⟩
    refine .inl (Set.mem_iUnion.mpr ⟨j, e, ?_⟩)
    simp only [u, y, applyMat, Fintype.sum_prod_type, mul_sum, mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem prod {G : D → E → A} (hK : BiCost z K c) (hG : BiCost z G d) :
    BiCost z (fun (i : I × D) (j : J × E) ↦ K i.1 j.1 * G i.2 j.2)
      (Fintype.card J * d + Fintype.card D * c) :=
  mix (fun _ ↦ K) (fun _ ↦ G) (fun _ ↦ hK) (fun _ ↦ hG)

end BiCost
end SparseCounting.Wide.Cyclo
