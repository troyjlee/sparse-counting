import SparseCounting.ShortKernel

/-!
# Polynomial lengths in the three transforms

The local coefficients have degree at most two, hence the paired
coefficients have degree at most four. All intermediate polynomials
fit into 12m+1 coefficients. Ordinary convolution is sufficient.
-/

noncomputable section
open Finset Polynomial
namespace SparseCounting.Short

variable (R : Type*) [CommRing R]

theorem unit_degree (a : Cell) (i j : F) : (unitAt R a i j).natDegree = 0 := by
  unfold unitAt
  split <;> simp

theorem shifted_unit_degree (a : Cell) (i j : F) :
    (X * unitAt R a i j).natDegree ≤ 2 := by
  refine natDegree_mul_le.trans ?_
  rw [unit_degree, add_zero]
  exact natDegree_X_le.trans (by decide)

theorem u_degree (p : Slot) (a : Cell) : (U R p a).natDegree ≤ 2 := by
  cases p with
  | none => exact (natDegree_add_le _ _).trans (by simp [unit_degree])
  | some p =>
    obtain ⟨i,j⟩ := p
    simp only [U]
    split_ifs
    · exact (natDegree_add_le _ _).trans (max_le (by simp [unit_degree])
        (natDegree_mul_le.trans (by simpa only [unit_degree,add_zero] using
          (natDegree_X_pow_le (R := R) 2))))
    · simp [unit_degree]
    · exact (natDegree_sub_le _ _).trans (max_le (by simp [unit_degree])
        (shifted_unit_degree R _ _ _))
    · exact (natDegree_add_le _ _).trans (max_le (by simp [unit_degree])
        (shifted_unit_degree R _ _ _))

theorem v_degree (p : Slot) (a : Cell) : (V R p a).natDegree ≤ 2 := by
  cases p with
  | none => exact (natDegree_add_le _ _).trans (by simp [unit_degree])
  | some p =>
    obtain ⟨i,j⟩ := p
    simp only [V]
    split_ifs
    · simp [unit_degree]
    · exact (natDegree_sub_le _ _).trans (max_le (by simp [unit_degree])
        (shifted_unit_degree R _ _ _))
    · simp [unit_degree]
    · exact (natDegree_add_le _ _).trans (max_le (by simp [unit_degree])
        (shifted_unit_degree R _ _ _))

theorem d_degree (z p : Slot) : (D R z p).natDegree ≤ 2 := by
  cases z <;> simp only [D] <;> split <;> simp [natDegree_X_pow_le]

theorem left_degree (p : Out) (a : In) : (left R p a).natDegree ≤ 4 :=
  natDegree_mul_le.trans (Nat.add_le_add (u_degree R _ _) (v_degree R _ _))

theorem right_degree (p : Out) (b : In) : (right R p b).natDegree ≤ 4 :=
  natDegree_mul_le.trans (Nat.add_le_add (v_degree R _ _) (u_degree R _ _))

theorem post_degree (z p : Out) : (post R z p).natDegree ≤ 4 :=
  natDegree_mul_le.trans (Nat.add_le_add (d_degree R _ _) (d_degree R _ _))

variable {R}

theorem compute_degree {m : ℕ} (A B : Buffer R m) (z : Word m Out) :
    (compute A B z).natDegree ≤ 12*m := by
  rw [show 12*m = 4*m+(4*m+0+(4*m+0)) by omega]
  apply sweep_degree (post R) (post_degree R)
  intro p
  exact natDegree_mul_le.trans (Nat.add_le_add
    (sweep_degree (left R) (left_degree R) (f := fun a ↦ C (A a)) (by simp) p)
    (sweep_degree (right R) (right_degree R) (f := fun b ↦ C (B b)) (by simp) p))

theorem sweep_alphabets : Fintype.card In = 16 ∧ Fintype.card Out = 25 := by
  simp [In,Out,Slot,Cell,F,ZMod.card]

end SparseCounting.Short
