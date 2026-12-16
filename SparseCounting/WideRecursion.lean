import SparseCounting.WideBatch

/-!
# Recursion for a scaled batch reduction

One level produces ρ groups of h products. Reconstruction works with
any common multiplier on these products, so the multiplier from the
next level is incurred only once.
-/

noncomputable section
namespace SparseCounting.Wide

variable {B : Type*} [CommRing B] {C : Set B} {g : B}
  {h n m u v ρ P j k c : ℕ}

/-- The two linear transforms of one reduction, allowing arbitrary
extra matrix axes. The first transform supplies all groups at once.
The second receives the results of the groups with a common scale. -/
def Layer (C : Set B) (h n m u v ρ P : ℕ) (g : B) : Prop :=
  ∀ (j : ℕ) (S : Set B)
    (x : Fin h → Left B (n*u^(j+1)) (m*v^(j+1)))
    (y : Fin h → Right B (n*u^(j+1)) (m*v^(j+1))),
    C ⊆ S → Given S x y →
    ∃ (T : Set B) (a : Fin ρ → Fin h → Left B (n*u^j) (m*v^j))
      (b : Fin ρ → Fin h → Right B (n*u^j) (m*v^j)),
      Builds S T (h*ρ*n^2*(u^2)^j*P) ∧ C ⊆ T ∧
      (∀ i, Given T (a i) (b i)) ∧
      (∀ z : B, Builds (T ∪ ⋃ i, outputs z (a i) (b i))
        (outputs (g*z) x y) (h*ρ*n^2*(u^2)^j*P))

theorem Layer.step (hl : Layer C h n m u v ρ P g) {z : B}
    (hb : Batch C h (n*u^j) (m*v^j) z c) :
    Batch C h (n*u^(j+1)) (m*v^(j+1)) (g*z)
      (h*ρ*n^2*(u^2)^j*P + ρ*c + h*ρ*n^2*(u^2)^j*P) := by
  intro S x y hs hi
  obtain ⟨T,a,b,ht,hc,ha,hz⟩ := hl j S x y hs hi
  have hm := Builds.batch (fun i ↦ outputs z (a i) (b i))
    (fun i ↦ hb T (a i) (b i) hc (ha i))
  rw [Fintype.card_fin] at hm
  exact (ht.chain hm.keep).chain (hz z)

theorem level_cost (hu : u^2 ≤ ρ) (j h n P D : ℕ) :
    h*ρ*n^2*(u^2)^j*P + ρ*(h*ρ^j*n^2*(D+2*j*P)) + h*ρ*n^2*(u^2)^j*P ≤
      h*ρ^(j+1)*n^2*(D+2*(j+1)*P) := by
  have hb := Nat.mul_le_mul_right P (Nat.mul_le_mul_left (h*ρ*n^2) (Nat.pow_le_pow_left hu j))
  refine (Nat.add_le_add (Nat.add_le_add_right hb _) hb).trans_eq ?_
  rw [pow_succ]
  ring

theorem Layer.iterate (hl : Layer C h n m u v ρ P g) (hu : u^2 ≤ ρ)
    (D : ℕ) (hb : Batch C h n m 1 (h*n^2*D)) (k : ℕ) :
    Batch C h (n*u^k) (m*v^k) (g^k) (h*ρ^k*n^2*(D+2*k*P)) := by
  induction k with
  | zero => simpa only [pow_zero,Nat.mul_one,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using hb
  | succ k ih =>
    rw [pow_succ' g]
    exact (hl.step ih).weaken (level_cost hu _ _ _ _ _)

def baseGates (n : ℕ) := Short.Circuit.constant * (Nat.clog 2 n+1)^5

theorem Layer.run (hl : Layer C h n m u v ρ P g) (hu : u^2 ≤ ρ)
    (hn : 0 < n) (hm : m^8 ≤ n) (k : ℕ) :
    Batch C h (n*u^k) (m*v^k) (g^k) (h*ρ^k*n^2*(baseGates n+2*k*P)) := by
  refine hl.iterate hu _ ?_ k
  unfold baseGates
  rw [mul_assoc h,mul_comm (n^2)]
  exact Batch.leaf C h hn hm

theorem output_cost {H D : ℕ} (hu : ρ ≤ u^2*D) (k n P : ℕ) :
    H*H*ρ^k*n^2*P ≤ (H*(n*u^k))^2 * (D^k*P) := by
  refine (Nat.mul_le_mul_right P (Nat.mul_le_mul_right (n^2)
    (Nat.mul_le_mul_left (H*H) (Nat.pow_le_pow_left hu k)))).trans_eq ?_
  rw [mul_pow, ← pow_mul, Nat.mul_comm 2 k, pow_mul]
  ring

end SparseCounting.Wide
