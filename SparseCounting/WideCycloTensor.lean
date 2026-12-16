import SparseCounting.WideCycloBuild

/-!
# Applying a tensor product to arbitrary vectors

Each coordinate may have its own kernel. A sequence of one-dimensional
maps suffices, with every intermediate vector shared among all later sums.
The transpose has the same bound. Neither the input nor the output is
required to be a pure tensor.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Cyclo

variable {A I J : Type*} [CommRing A] {κ L c : ℕ}

/-- One matrix per axis, indexed output-first. -/
abbrev Axes (κ : ℕ) (I J A : Type*) := Fin κ → I → J → A

def flipAxes (K : Axes κ I J A) : Axes κ J I A := fun r j i ↦ K r i j

def matrix (K : Axes κ I J A) (i : Fin κ → I) (j : Fin κ → J) :=
  ∏ r, K r (i r) (j r)

theorem matrix_flip (K : Axes κ I J A) (i : Fin κ → I) (j : Fin κ → J) :
    matrix (flipAxes K) j i = matrix K i j := rfl

variable [Fintype J]

def act (K : Axes κ I J A) (x : (Fin κ → J) → A) (i : Fin κ → I) :=
  ∑ j, matrix K i j * x j

def linear (K : Axes κ I J A) : ((Fin κ → J) → A) →ₗ[A] ((Fin κ → I) → A) where
  toFun := act K
  map_add' x y := by
    funext i
    simp only [act, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' z x := by
    funext i
    simp only [act, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem act_succ (K : Axes (κ+1) I J A) (x : (Fin (κ+1) → J) → A) (i : Fin (κ+1) → I) :
    act K x i =
      ∑ a : J, K 0 (i 0) a *
        act (fun r : Fin κ ↦ K r.succ) (fun j ↦ x (Fin.cons a j)) (Fin.tail i) := by
  unfold act
  rw [← (Fin.consEquiv (fun _ : Fin (κ+1) ↦ J)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  change matrix K i (Fin.cons a j) * x (Fin.cons a j) = _
  rw [matrix, Fin.prod_univ_succ, Fin.cons_zero, mul_assoc]
  simp only [Fin.cons_succ]
  rfl

variable [Fintype I]

theorem act_transpose (K : Axes κ I J A) (x : (Fin κ → J) → A) (y : (Fin κ → I) → A) :
    ∑ i, act K x i * y i = ∑ j, x j * act (flipAxes K) y j := by
  simp only [act, sum_mul, mul_sum, matrix_flip]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  ring

/-- Near-linear in the size of the largest intermediate box. -/
def axisCost (κ L c : ℕ) := κ * L^κ * (L * (c+2))

theorem axisCost_succ (κ L c : ℕ) :
    axisCost (κ+1) L c = L * axisCost κ L c + L^(κ+1) * (L * (c+2)) := by
  unfold axisCost
  rw [pow_succ]
  ring

variable {S : Set A}

/-- Entry costs can be paid anew in each dot product. Reuse of intermediate
vectors, in contrast, is essential and is certified by the batch trace. -/
theorem act_build (K : Axes κ I J A) (hI : Fintype.card I ≤ L) (hJ : Fintype.card J ≤ L)
    (hK : ∀ r i j, Builds S {K r i j} c) (x : (Fin κ → J) → A) (hx : ∀ j, Ready S (x j)) :
    Builds S (Set.range (act K x)) (axisCost κ L c) := by
  induction κ with
  | zero =>
    apply Builds.wire
    rintro _ ⟨i, rfl⟩
    rw [act, Fintype.sum_subsingleton _ (fun a ↦ Fin.elim0 a)]
    simpa only [matrix, Fintype.prod_empty, one_mul] using hx (fun a ↦ Fin.elim0 a)
  | succ κ ih =>
    let K' : Axes κ I J A := fun r ↦ K r.succ
    let y (a : J) := act K' (fun j ↦ x (Fin.cons a j))
    have h₁ : Builds S (⋃ a, Set.range (y a)) (L * axisCost κ L c) := by
      refine (Builds.batch (fun a ↦ Set.range (y a)) ?_).weaken (Nat.mul_le_mul_right _ hJ)
      intro a
      exact ih K' (fun r i j ↦ hK r.succ i j) _ (fun _ ↦ hx _)
    let T := S ∪ ⋃ a, Set.range (y a)
    have hy (a : J) (i : Fin κ → I) : Ready T (y a i) :=
      .inl (.inr (Set.mem_iUnion.mpr ⟨a, i, rfl⟩))
    have hcard : Fintype.card (Fin (κ+1) → I) ≤ L^(κ+1) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_le_pow_left hI _
    rw [axisCost_succ]
    refine h₁.keep.chain ((Builds.table (act K x) ?_).weaken (Nat.mul_le_mul_right _ hcard))
    intro i
    rw [act_succ]
    refine (Builds.sum (fun a ↦ K 0 (i 0) a * y a (Fin.tail i)) ?_).weaken
      (Nat.mul_le_mul_right _ hJ)
    intro a
    have hk : Builds T {K 0 (i 0) a} c :=
      (hK _ _ _).input (fun _ h ↦ .inl (.inl h))
    exact build_mul hk (Builds.single (n := 0) (hy a _))

theorem transpose_build (K : Axes κ I J A) (hI : Fintype.card I ≤ L) (hJ : Fintype.card J ≤ L)
    (hK : ∀ r i j, Builds S {K r i j} c) (x : (Fin κ → I) → A) (hx : ∀ i, Ready S (x i)) :
    Builds S (Set.range (act (flipAxes K) x)) (axisCost κ L c) :=
  act_build _ hJ hI (fun r j i ↦ hK r i j) _ hx

end SparseCounting.Wide.Cyclo
