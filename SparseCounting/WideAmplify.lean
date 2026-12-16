import SparseCounting.WideRestriction

/-!
# From one finite restriction to the recursive algorithm
-/

noncomputable section
namespace SparseCounting.Wide.Axis
variable {B : Type*} [CommRing B] {C : Set B} {g : B}
  {n m h u v ρ c P : ℕ}

theorem Restriction.layer
    (U : Restriction C (Fin h) (Fin ρ × Fin h) n m n (n*u) (m*v) (n*u) g c)
    (hv : v ≤ u) (hc : 2*c ≤ h*ρ*n^2*P) : Layer C h n m u v ρ P g := by
  intro j
  rw [pow_succ' u,pow_succ' v,← mul_assoc n,← mul_assoc m]
  intro S x y hs hxy
  let A := along (u^j) (v^j) U.left x
  let D := along (v^j) (u^j) U.right y
  let T := S ∪ (wires A ∪ wires D)
  have hu : u^j*u^j*(2*c) ≤ h*ρ*n^2*(u^2)^j*P := by
    refine (Nat.mul_le_mul_left (u^j*u^j) hc).trans_eq ?_
    rw [← sq, ← pow_mul, ← pow_mul u 2, Nat.mul_comm j 2]
    ring
  refine ⟨T,fun i j ↦ A (i,j),fun i j ↦ D (i,j),?_,hs.trans Set.subset_union_left,?_,?_⟩
  · have hx : Supplies S (wires x) := by
      rintro _ ⟨⟨i,j,k⟩,rfl⟩
      exact hxy.1 i j k
    have hy : Supplies S (wires y) := by
      rintro _ ⟨⟨i,j,k⟩,rfl⟩
      exact hxy.2 i j k
    refine (U.transform x y hs hx hy).weaken (le_trans ?_ hu)
    have hvr := Nat.pow_le_pow_left hv j
    refine (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hvr))
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hvr))).trans_eq ?_
    ring
  · exact fun i ↦ ⟨fun j a b ↦ .inl (.inr (.inl (has A (i,j) a b))),
      fun j a b ↦ .inl (.inr (.inr (has D (i,j) a b)))⟩
  · intro z
    exact (recover U x y (hs.trans Set.subset_union_left) z).weaken
      ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left c (by decide : 0 < 2))).trans hu)

end SparseCounting.Wide.Axis
