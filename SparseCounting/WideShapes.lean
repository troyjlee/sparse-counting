import SparseCounting.WideMonoid
import SparseCounting.WideWindowPoly

/-!
# Shape arithmetic for finite matrix products
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Net
open Window

def pairs (a b d e : ℕ) :
    (Fin a × Fin b) × Fin d × Fin e ≃ Fin (a*d) × Fin (b*e) :=
  (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)

def triples (a b c d e f : ℕ) :
    (Fin a × Fin b × Fin c) × Fin d × Fin e × Fin f ≃
    Fin (a*d) × Fin (b*e) × Fin (c*f) :=
  (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr finProdFinEquiv (pairs b c e f))

theorem mm_mul (a b c d e f : ℕ) :
    (mm a b c).kind * (mm d e f).kind = (mm (a*d) (b*e) (c*f)).kind :=
  Rename.eq (T := (mm a b c).prod (mm d e f)) ⟨pairs a b d e,pairs b c e f,pairs a c d f,
    triples a b c d e f,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩

def toUnit (I : Type) [Subsingleton I] (i : I) : I ≃ Unit where
  toFun _ := ()
  invFun _ := i
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := rfl

theorem mm_one : (mm 1 1 1).kind = 1 :=
  Rename.eq (U := scalar) ⟨toUnit _ (0,0),toUnit _ (0,0),toUnit _ (0,0),
    toUnit _ (0,0,0),fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem mm_pow (a b c n : ℕ) :
    (mm a b c).kind^n = (mm (a^n) (b^n) (c^n)).kind := by
  induction n with
  | zero => simp [mm_one]
  | succ n ih => rw [pow_succ,ih,mm_mul,pow_succ,pow_succ,pow_succ]

theorem mm_all {I : Type} [Fintype I] (x y z : I → ℕ) :
    (∏ i : I, (mm (x i) (y i) (z i)).kind) =
      (mm (∏ i, x i) (∏ i, y i) (∏ i, z i)).kind := by
  classical
  suffices ∀ s : Finset I, (∏ i ∈ s, (mm (x i) (y i) (z i)).kind) =
      (mm (∏ i ∈ s, x i) (∏ i ∈ s, y i) (∏ i ∈ s, z i)).kind from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [mm_one]
  | insert i s hi ih => simp only [prod_insert hi,ih,mm_mul]

theorem shared_shape (l : Leg) (n : ℕ) :
    (B l n).kind = (mm (if l = .Y then n else 1) (if l = .Z then n else 1)
      (if l = .X then n else 1)).kind := by
  cases l <;> rfl

theorem B_all {I : Type} [Fintype I] (l : I → Leg) (v : I → ℕ) :
    (∏ i, (B (l i) (v i)).kind) =
      (mm (∏ i, if l i = .Y then v i else 1) (∏ i, if l i = .Z then v i else 1)
        (∏ i, if l i = .X then v i else 1)).kind := by
  simp_rw [shared_shape]
  exact mm_all _ _ _

theorem B_pow (l : Leg) (n k : ℕ) : (B l n).kind^k = (B l (n^k)).kind := by
  cases l <;> simp only [B,mm_pow,one_pow]

theorem D_pow (n k : ℕ) : (D n).kind^k = (D (n^k)).kind :=
  (map_pow diagHom n k).symm

end SparseCounting.Wide.Net
