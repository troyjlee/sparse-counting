import SparseCounting.ShortCube

/-!
# Adding one parity to a family of coordinate subcubes

The zero vector always remains in the kernel. Each other vector
survives exactly half of the possible new rows.
-/

noncomputable section
open Finset
namespace SparseCounting.Short

variable {m r : ℕ}

def prepend (a : Vec m) (P : Rows m r) : Rows m (r+1) := Fin.cons a P

theorem extend_kernel (a : Vec m) (P : Rows m r) (T : Finset (Fin m)) :
    ker (prepend a P) T = (ker P T).filter (fun x ↦ a ⬝ᵥ x = 0) := by
  ext x
  simp only [ker, mem_filter, label, funext_iff, Fin.forall_fin_succ, prepend,
    Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
  tauto

theorem parity_half (x : Vec m) (hx : x ≠ 0) :
    2 * (∑ a : Vec m, if a ⬝ᵥ x = 0 then 1 else 0 : ℕ) = 2^m := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hx1 : x i = 1 := (show ∀ a : F, a ≠ 0 → a = 1 by decide) _ hi
  let e := Equiv.addRight (Pi.single i 1 : Vec m)
  let f (a : Vec m) : ℕ := if a ⬝ᵥ x = 0 then 1 else 0
  have h (a : Vec m) : f a + f (e a) = 1 := by
    simp only [f,e,Equiv.coe_addRight,add_dotProduct,single_dotProduct,hx1,one_mul]
    exact (show ∀ b : F, (if b = 0 then 1 else 0) + (if b+1 = 0 then 1 else 0) = (1:ℕ)
      by decide) _
  change 2 * ∑ a, f a = _
  rw [two_mul]
  nth_rw 2 [← Equiv.sum_comp e f]
  rw [← sum_add_distrib]
  simp [h]

theorem extend_average (P : Rows m r) (T : Finset (Fin m)) :
    2 * (∑ a, #(ker (prepend a P) T)) = 2^m * (#(ker P T) + 1) := by
  simp_rw [extend_kernel, card_filter]
  rw [sum_comm, mul_sum]
  have he (x : Vec m) : 2 * (∑ a : Vec m, if a ⬝ᵥ x = 0 then 1 else 0 : ℕ) =
      2^m + if x = 0 then 2^m else 0 := by
    by_cases h : x = 0
    · subst x; simp [two_mul]
    · rw [parity_half x h]; simp [h]
  simp only [he, sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq', zero_mem, ite_true]
  ring

variable {ι : Type} (D : Finset ι) (T : ι → Finset (Fin m))

def potential (P : Rows m r) := ∑ i ∈ D, #(ker P (T i))

/-- Exhaust just the next row, with all preceding rows fixed. -/
def best (P : Rows m r) : Vec m :=
  (univ.exists_min_image (fun a ↦ potential D T (prepend a P)) univ_nonempty).choose

theorem best_bound (P : Rows m r) :
    2 * potential D T (prepend (best D T P) P) ≤ potential D T P + #D := by
  have h (a : Vec m) : potential D T (prepend (best D T P) P) ≤
      potential D T (prepend a P) :=
    (univ.exists_min_image (fun a ↦ potential D T (prepend a P)) univ_nonempty).choose_spec.2
      a (mem_univ _)
  have hh := Nat.mul_le_mul_left 2 (sum_le_sum (s := univ) (fun a _ ↦ h a))
  rw [sum_const, card_univ, vec_card, smul_eq_mul, mul_left_comm] at hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos m)
  refine hh.trans_eq ?_
  unfold potential
  rw [sum_comm, mul_sum]
  simp_rw [extend_average, ← mul_sum, sum_add_distrib]
  simp

end SparseCounting.Short
