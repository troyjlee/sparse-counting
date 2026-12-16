import SparseCounting.WideDescent

/-!
# Removing the powers of two and three without division

A recursive Bézout circuit uses only 3x − 2x = x. Its costs depend on
the exponents, not on the sizes of the scales or on the input ring.
-/

namespace SparseCounting.Wide
variable {R : Type*} [CommRing R] {S : Set R} {x : R} {a b : ℕ}

theorem Ready.left {T : Set R} (hx : Ready S x) : Ready (S ∪ T) x :=
  hx.lift fun _ hi ↦ .inl (.inl hi)

theorem Ready.last {y : R} : Ready (S ∪ {y}) y := .inl (.inr rfl)

theorem twice (hx : Ready S x) : Builds S {2*x} 1 := by
  rw [two_mul]; exact Builds.add hx hx

theorem thrice (hx : Ready S x) : Builds S {3*x} 2 := by
  rw [show 3*x = 2*x+x by ring]
  exact (twice hx).keep.chain (m := 1) (Builds.add .last hx.left)

theorem recover_one (h2 : Ready S (2^a*x)) (h3 : Ready S (3*x)) :
    Builds S {x} (3*a) := by
  induction a generalizing x S with
  | zero =>
    rw [pow_zero, one_mul] at h2
    exact Builds.single h2
  | succ a ih =>
    rw [pow_succ,mul_assoc] at h2
    have ht : Builds S {3*(2*x)} 1 := by
      rw [show 3*(2*x) = 2*(3*x) by ring]; exact twice h3
    have h := ht.keep.chain (ih h2.left .last)
    rw [show 3*(a+1) = 1+3*a+2 by omega]
    refine h.keep.chain ?_
    have hh := Builds.sub (S := S ∪ {2*x}) h3.left (Ready.last (y := 2*x))
    rwa [show 3*x-2*x = x by ring] at hh

theorem recover_both (h2 : Ready S (2^a*x)) (h3 : Ready S (3^b*x)) :
    Builds S {x} ((2+3*a)*b) := by
  induction b generalizing x S with
  | zero =>
    rw [pow_zero,one_mul] at h3
    exact Builds.single h3
  | succ b ih =>
    rw [pow_succ,mul_assoc] at h3
    have ht : Builds S {2^a*(3*x)} 2 := by
      rw [show 2^a*(3*x) = 3*(2^a*x) by ring]; exact thrice h2
    have h := ht.keep.chain (ih .last h3.left)
    rw [Nat.mul_succ,show (2+3*a)*b+(2+3*a) = 2+(2+3*a)*b+3*a by omega]
    exact h.keep.chain (recover_one h2.left .last)

variable {ι : Type*} [Fintype ι]

theorem combine {m n : ℕ} (y : ι → R)
    (h2 : Builds S (Set.range (fun i ↦ 2^a*y i)) m)
    (h3 : Builds S (Set.range (fun i ↦ 3^b*y i)) n) :
    Builds S (Set.range y) (m+n+Fintype.card ι*((2+3*a)*b)) := by
  refine (h2.join h3).chain (Builds.table y (fun i ↦ ?_))
  exact recover_both (.inl (.inl ⟨i,rfl⟩)) (.inl (.inr ⟨i,rfl⟩))

open Cyclo

/-- A run may use any powers of the root for free. All other constants
must be built inside its gate budget. -/
def Scaled (S : Set R) (y : ι → R) (q e cost : ℕ) : Prop :=
  Builds (source q S)
    (Set.range (fun i ↦ (q : Ext R q)^e * embed R q (y i))) cost

theorem Scaled.down {p k cost e : ℕ} (hp : p.Prime) {y : ι → R}
    (h : Scaled S y (p^(k+1)) e cost) :
    Builds S (Set.range (fun i ↦ (p : R)^((k+1)*e)*y i))
      (cost*(2*(p^(k+1))^2)+Fintype.card ι*2) := by
  apply descend hp
  simpa only [Scaled,map_mul,pow_mul,map_pow,map_natCast,Nat.cast_pow] using h

def gateBound (l m n k e j d : ℕ) :=
  (m*(2*(2^(k+1))^2)+l*2) + (n*(2*(3^(j+1))^2)+l*2)
    + l*((2+3*((k+1)*e))*((j+1)*d))

/-- Descent of two entire circuit traces. Their orders, scales and gate
counts may all differ. There is no nonvanishing hypothesis. -/
theorem two_runs {k j m n e d : ℕ} {y : ι → R}
    (h2 : Scaled S y (2^(k+1)) e m) (h3 : Scaled S y (3^(j+1)) d n) :
    Builds S (Set.range y) (gateBound (Fintype.card ι) m n k e j d) := by
  have hu := h2.down Nat.prime_two
  have hv := h3.down Nat.prime_three
  norm_num only [Nat.cast_ofNat] at hu hv
  exact combine y hu hv

end SparseCounting.Wide
