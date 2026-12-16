import SparseCounting.ShortDigit

/-!
# Applying a tensor power by successive one-coordinate transforms

The recursive calls are indexed only by the first input digit.
After tabulating them, the last loop forms a linear combination
for each output word. The paired alphabets have at most 25 symbols.
-/

noncomputable section
open Finset Polynomial
namespace SparseCounting.Short

variable {R : Type*} [CommRing R]
variable {α β : Type} [Fintype α] {m : ℕ} (W : β → α → Polynomial R)

def sweep : (n : ℕ) → (Word n α → Polynomial R) → Word n β → Polynomial R
  | 0, f => fun _ ↦ f Fin.elim0
  | n+1, f =>
    let tab := fun a ↦ sweep n (fun x ↦ f (Fin.cons a x))
    fun z ↦ ∑ a, W (z 0) a * tab a (fun i ↦ z i.succ)

def tensor (z : Word m β) (a : Word m α) := ∏ i, W (z i) (a i)

theorem sweep_spec (f : Word m α → Polynomial R) (z : Word m β) :
    sweep W m f z = ∑ x, tensor W z x * f x := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [sweep,tensor,Finset.univ_eq_empty,prod_empty,one_mul]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [sweep, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) ↦ α))
      (fun x ↦ tensor W z x * f x), Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    dsimp only
    rw [ih,mul_sum]
    apply sum_congr rfl
    intro v _
    change W (z 0) a * (_ * f (Fin.cons a v)) = tensor W z (Fin.cons a v) * _
    rw [← mul_assoc]
    unfold tensor
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rfl

theorem sweep_degree {s : ℕ} (hw : ∀ i j, (W i j).natDegree ≤ 4)
    {f : Word m α → Polynomial R} (hf : ∀ x, (f x).natDegree ≤ s) (z : Word m β) :
    (sweep W m f z).natDegree ≤ 4*m+s := by
  induction m with
  | zero => simpa [sweep] using hf Fin.elim0
  | succ n ih =>
    rw [sweep]
    apply natDegree_sum_le_of_forall_le
    intro i _
    have hs := ih (f := fun x ↦ f (Fin.cons i x)) (fun _ ↦ hf _) (fun j ↦ z j.succ)
    exact natDegree_mul_le.trans ((Nat.add_le_add (hw _ _) hs).trans (by omega))

/-- Polynomial operations including the leaf reads. -/
def operations (a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => a * operations a b n + 2*a*b^(n+1)

theorem operations_bound {a b : ℕ} (ha : a ≤ 25) (hb : b ≤ 25) (m : ℕ) :
    operations a b m ≤ (50*m+1) * 25^m := by
  induction m with
  | zero => simp [operations]
  | succ n ih =>
    rw [operations]
    refine (Nat.add_le_add (Nat.mul_le_mul ha ih)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) (Nat.pow_le_pow_left hb (n+1)))).trans_eq ?_
    rw [pow_succ]
    ring

end SparseCounting.Short
