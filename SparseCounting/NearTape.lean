import SparseCounting.NearBatch

/-!
# Splitting a binary random tape

This permutation of the bits makes the random input one ordinary
fixed-length bit vector. There is no resampling step.
-/

noncomputable section
open Finset
namespace SparseCounting.Nearest.Schedule

variable {N d : ℕ}

def blocks (a b : ℕ) : Bits (a*b) ≃ (Fin a → Bits b) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

def cut (a b : ℕ) : Bits (a+b) ≃ Bits a × Bits b :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

def maskBits (g : ℕ) : Bits g ≃ Mask g :=
  (Equiv.refl (Fin g)).arrowCongr finTwoEquiv.symm

variable (S : Schedule N d)

def unpack : Bits S.bits ≃ S.Tape :=
  (blocks _ _).trans ((Equiv.refl (Fin S.r)).arrowCongr
    ((cut _ _).trans ((Equiv.refl (Bits S.B.coins.seed)).prodCongr
      ((blocks 6 S.g).trans ((Equiv.refl _).arrowCongr (maskBits S.g))))))

variable [NeZero N]

def run (X Y : Data N d) (u : Bits S.bits) := S.solve X Y (S.unpack u)

theorem failure_eq (X Y : Data N d) :
    chance (fun u ↦ Failure X Y (S.run X Y u)) = S.risk X Y := by
  let f (w : S.Tape) := flag (Failure X Y (S.solve X Y w))
  unfold risk chance avg run
  rw [Fintype.card_congr S.unpack, Equiv.sum_comp S.unpack f]

end SparseCounting.Nearest.Schedule
