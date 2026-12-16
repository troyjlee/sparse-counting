import SparseCounting.WideReplicate

/-!
# Tensor product of a restriction and its input-exchanged copy

Apply the two factors one after the other. The product shapes account
for every matrix and copy axis. The gate cost per source entry adds,
including the case of unequal outside lengths before symmetrization.
-/

noncomputable section
namespace SparseCounting.Wide.Axis
variable {B : Type*} [CommRing B] {C : Set B} {g : B}
  {ι κ : Type} [Fintype ι] [Fintype κ] {a b d n m w P h : ℕ}

def Scheme.symmetrize (U : Scheme C ι κ a b d n m w g P) :
    Scheme C (ι × ι) (κ × κ) (a*d) (b^2) (a*d) (n*w) (m^2) (n*w) (g^2) (P+P) := by
  let A := (U.axes w m n).groups ι
  let D := (U.swap.axes a b d).groups κ
  let E := permute C (Equiv.prodComm ι κ)
    (finCongr (Nat.mul_comm w a)) (finCongr (Nat.mul_comm m b)) (finCongr (Nat.mul_comm n d))
  have hU := (A.comp E).comp D
  rw [one_mul,add_zero,Nat.mul_comm d a,Nat.mul_comm w n] at hU
  rw [sq,sq,sq]
  exact hU

def Scheme.pairFin (U : Scheme C (Fin h) κ a b d n m w g P) :
    Scheme C (Fin (h*h)) (κ × κ) (a*d) (b^2) (a*d) (n*w) (m^2) (n*w) (g^2) (P+P) := by
  let A := permute C (finProdFinEquiv (m := h) (n := h))
    (Equiv.refl (Fin (n*w))) (Equiv.refl (Fin (m^2))) (Equiv.refl (Fin (n*w)))
  have hU := A.comp U.symmetrize
  rw [mul_one,zero_add] at hU
  exact hU

/-- Charge the two input maps against S times the middle width and
the output map against S². Only the two outside axes are widened. -/
def Scheme.outside (U : Scheme C ι κ a b a n m n g P)
    {S u v : ℕ} (hd : a ∣ S) (hb : b ≤ S) (hf : a*u ≤ n) (hj : b*v ≤ m) :
    Restriction C ι κ S b S (S*u) (b*v) (S*u) g (Fintype.card κ*S*S*P) := by
  let z := S/a
  have hz : a*z = S := Nat.mul_div_cancel' hd
  have V := U.axes z 1 z
  rw [mul_one b,mul_one m,hz] at V
  have hv : S*u ≤ n*z := by
    rw [← hz,mul_right_comm]
    exact Nat.mul_le_mul_right _ hf
  exact (V.bound hb hb).shrink (Fin.castLEEmb hv) (Fin.castLEEmb hj) (Fin.castLEEmb hv)

end SparseCounting.Wide.Axis
