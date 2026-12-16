import SparseCounting.Nearest

/-!
# Projecting a coordinate subcube to binary labels

A nonsurjective linear labeling spends at least twice the minimum
kernel size. This will let us count bad subcubes with an integer
potential, without constructing an extension field.
-/

noncomputable section
open Finset
namespace SparseCounting.Short

abbrev F := ZMod 2
abbrev Word (m : ℕ) (α : Type) := Fin m → α
abbrev Vec (m : ℕ) := Word m F
abbrev Rows (m r : ℕ) := Fin r → Vec m

variable {m r : ℕ}

theorem vec_card (m : ℕ) : Fintype.card (Vec m) = 2^m := by
  simp [Vec, Word, F, ZMod.card]

def cube (T : Finset (Fin m)) : Finset (Vec m) :=
  univ.filter fun x ↦ ∀ i, i ∉ T → x i = 0

theorem mem_cube {T : Finset (Fin m)} {x : Vec m} :
    x ∈ cube T ↔ ∀ i, i ∉ T → x i = 0 := by simp [cube]

theorem cube_card (T : Finset (Fin m)) : #(cube T) = 2^#T := by
  let e : (↥T → F) ≃ ↥(cube T) := {
    toFun := fun f ↦ ⟨fun i ↦ if hi : i ∈ T then f ⟨i,hi⟩ else 0,
      mem_cube.mpr (by intro i hi; simp [hi])⟩
    invFun := fun x i ↦ x.val i
    left_inv := by intro f; funext i; simp
    right_inv := by
      intro x
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ T
      · simp [hi]
      · simp [hi, mem_cube.mp x.property i hi] }
  simpa [F, ZMod.card] using Fintype.card_congr e.symm

def label (P : Rows m r) (x : Vec m) : Vec r := fun i ↦ P i ⬝ᵥ x

def ker (P : Rows m r) (T : Finset (Fin m)) := (cube T).filter fun x ↦ label P x = 0

def Covers (P : Rows m r) (T : Finset (Fin m)) := ∀ y, ∃ x ∈ cube T, label P x = y

theorem zero_mem (P : Rows m r) (T : Finset (Fin m)) : 0 ∈ ker P T := by
  simp [ker, cube, label, funext_iff]

theorem sub_mem {T : Finset (Fin m)} {x y : Vec m} (hx : x ∈ cube T) (hy : y ∈ cube T) :
    x-y ∈ cube T :=
  mem_cube.mpr fun i hi ↦ by simp [mem_cube.mp hx i hi, mem_cube.mp hy i hi]

theorem label_sub (P : Rows m r) (x y : Vec m) :
    label P (x-y) = label P x - label P y := by
  funext i
  exact dotProduct_sub _ _ _

theorem fiber_bound (P : Rows m r) (T : Finset (Fin m)) :
    2^#T ≤ #((cube T).image (label P)) * #(ker P T) := by
  let U := (cube T).image (label P)
  have he (y : ↥U) : ∃ x ∈ cube T, label P x = y.val := mem_image.mp y.property
  choose f hf hg using he
  let key (x : ↥(cube T)) : ↥U := ⟨label P x.val, mem_image_of_mem _ x.property⟩
  let inject (x : ↥(cube T)) : ↥U × ↥(ker P T) :=
    (key x, ⟨x.val - f (key x), mem_filter.mpr ⟨sub_mem x.property (hf _), by
      rw [label_sub, hg]; exact sub_self _⟩⟩)
  have hi : Function.Injective inject := by
    intro x y h
    have hk : key x = key y := congrArg Prod.fst h
    have hs : x.val - f (key x) = y.val - f (key y) := congrArg (fun p ↦ p.2.val) h
    rw [hk] at hs
    exact Subtype.ext (sub_left_inj.mp hs)
  simpa only [Fintype.card_coe, Fintype.card_prod, cube_card, U] using
    Fintype.card_le_of_injective inject hi

theorem kernel_cost (P : Rows m r) (T : Finset (Fin m)) :
    2^#T ≤ 2^r * #(ker P T) := by
  refine (fiber_bound P T).trans (Nat.mul_le_mul_right _ ?_)
  exact (card_le_univ _).trans_eq (vec_card _)

theorem missing_cost (P : Rows m r) (T : Finset (Fin m)) (hn : ¬ Covers P T) :
    2 * 2^#T ≤ 2^r * #(ker P T) := by
  unfold Covers at hn
  push Not at hn
  obtain ⟨z,hz⟩ := hn
  let U := (cube T).image (label P)
  let e := Equiv.addRight z
  have hd : Disjoint U (U.image e) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨_,hu',he⟩ := mem_image.mp hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu'
    apply hz (x-y) (sub_mem hx hy)
    rw [label_sub, ← he]
    exact add_sub_cancel_left _ _
  have hu := card_le_univ (U ∪ U.image e)
  rw [card_union_of_disjoint hd, card_image_of_injective _ e.injective, vec_card,
    ← two_mul] at hu
  refine (Nat.mul_le_mul_left 2 (fiber_bound P T)).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hu

end SparseCounting.Short
