import SparseCounting.ShortKernel
import SparseCounting.ShortPacking

/-!
# Which entries the sparse product computes

Two retained patterns specify a block. The inner digits range freely
at holes and must vanish at tags. The free output digits are exactly
the complementary coordinates.
-/

noncomputable section
open Finset
namespace SparseCounting.Short

def node (s : Option F) (j : F) : Slot := s.map fun b ↦ (b,j)

variable (R : Type*) [CommRing R]

theorem node_digit (s : Option F) (j : F) (hj : s = none → j = 0) (a b : Cell) :
    digit R (node s j) a b =
      ∑ k : F, if (s = none ∨ k = 0) ∧ first s k = a ∧ (k,j) = b then 1 else 0 := by
  cases s with
  | none => rw [hj rfl]; rfl
  | some i => rfl

def gate (s t : Option F) (j l : F) (a b : In) (u : Cell) : R :=
  if (s = none ∨ u.1 = 0) ∧ (t = none ∨ u.2 = 0) ∧
    (first s u.1,(u.2,l)) = a ∧ ((u.1,j),first t u.2) = b then 1 else 0

theorem route_digit (s t : Option F) (j l : F) (hj : s = none → j = 0)
    (hl : t = none → l = 0) (a b : In) :
    pairDigit R (node s j, node t l) a b = ∑ u : Cell, gate R s t j l a b u := by
  rw [pairDigit, node_digit R s j hj, node_digit R t l hl, sum_mul_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro p _
  obtain ⟨a,a'⟩ := a
  obtain ⟨b,b'⟩ := b
  simp only [gate, Prod.mk.injEq, ite_mul, one_mul, zero_mul, ← ite_and]
  congr 1
  apply propext
  tauto

variable {m : ℕ}

def outKey (s t : Pattern m) (j l : Vec m) : Word m Out :=
  fun i ↦ (node (s i) (j i),node (t i) (l i))

def keyA (s : Pattern m) (k p l : Vec m) : Word m In :=
  fun i ↦ (first (s i) (k i),(p i,l i))

def keyB (t : Pattern m) (k p j : Vec m) : Word m In :=
  fun i ↦ ((k i,j i),first (t i) (p i))

theorem inner_iff (s : Pattern m) (k : Vec m) :
    k ∈ cube (holes s) ↔ ∀ i, s i = none ∨ k i = 0 := by
  simp only [mem_cube,hole_iff, or_iff_not_imp_left]

theorem outer_iff (s : Pattern m) (j : Vec m) :
    j ∈ cube (free s) ↔ ∀ i, s i = none → j i = 0 := by
  simp [mem_cube,free,hole_iff]

theorem route_term (s t : Pattern m) (j l : Vec m) (a b : Word m In) (k p : Vec m) :
    (∏ i, gate R (s i) (t i) (j i) (l i) (a i) (b i) (k i,p i)) =
      if k ∈ cube (holes s) ∧ p ∈ cube (holes t) ∧ keyA s k p l = a ∧ keyB t k p j = b
      then 1 else 0 := by
  simp only [gate,prod_boole,mem_univ,true_implies,forall_and,inner_iff,
    funext_iff,keyA,keyB]

theorem route_entries (s t : Pattern m) {j l : Vec m}
    (hj : j ∈ cube (free s)) (hl : l ∈ cube (free t)) (a b : Word m In) :
    entries R (outKey s t j l) a b =
      ∑ k ∈ cube (holes s), ∑ p ∈ cube (holes t),
        if keyA s k p l = a ∧ keyB t k p j = b then 1 else 0 := by
  let e := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ ↦ F) (fun _ ↦ F)
  simp only [entries, outKey, route_digit R _ _ _ _ (fun h ↦ (outer_iff _ _).mp hj _ h)
    (fun h ↦ (outer_iff _ _).mp hl _ h)]
  rw [Fintype.prod_sum (κ := fun _ : Fin m ↦ Cell), ← Equiv.sum_comp e.symm
    (fun v ↦ ∏ i, gate R (s i) (t i) (j i) (l i) (a i) (b i) (v i)), Fintype.sum_prod_type]
  change (∑ k : Vec m, ∑ p : Vec m, ∏ i,
    gate R (s i) (t i) (j i) (l i) (a i) (b i) (k i,p i)) = _
  simp only [route_term, ite_and]
  have hs (S : Finset (Vec m)) (f : Vec m → R) :
      ∑ i ∈ S, f i = ∑ i, if i ∈ S then f i else 0 := by
    rw [← sum_filter]; simp
  rw [hs (cube (holes s))]
  apply sum_congr rfl
  intro k _
  by_cases hk : k ∈ cube (holes s)
  · simp only [hk,ite_true]
    rw [hs (cube (holes t))]
  · simp [hk]

variable {R}

theorem contract (A B : Buffer R m) (s t : Pattern m) {j l : Vec m}
    (hj : j ∈ cube (free s)) (hl : l ∈ cube (free t)) :
    sparse A B (outKey s t j l) =
      ∑ k ∈ cube (holes s), ∑ p ∈ cube (holes t),
        A (keyA s k p l) * B (keyB t k p j) := by
  rw [sparse_spec]
  simp only [route_entries R s t hj hl, mul_sum]
  rw [← sum_product']
  simp_rw [← sum_product' (cube (holes s)) (cube (holes t))]
  rw [sum_comm]
  apply sum_congr rfl
  rintro ⟨k,p⟩ _
  rw [sum_product]
  simp [ite_and,mul_ite]

end SparseCounting.Short
