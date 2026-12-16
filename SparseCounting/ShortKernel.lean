import SparseCounting.ShortSweep

/-!
# Pairing a sparse product with its transpose

Use one alphabet of 16 input pairs and 25 output pairs. The two
linear input transforms, pointwise multiplication and one output
transform recover the desired sparse product in coefficient 4m.
-/

noncomputable section
open Finset Polynomial
namespace SparseCounting.Short

abbrev In := Cell × Cell
abbrev Out := Slot × Slot
abbrev Buffer (R : Type*) (m : ℕ) := Word m In → R

variable (R : Type*) [CommRing R]

def left (p : Out) (a : In) := U R p.1 a.1 * V R p.2 a.2
def right (p : Out) (b : In) := V R p.1 b.1 * U R p.2 b.2
def post (z p : Out) := D R z.1 p.1 * D R z.2 p.2
def pairDigit (z : Out) (a b : In) := digit R z.1 a.1 b.1 * digit R z.2 b.2 a.2

theorem paired (z : Out) (a b : In) :
    Leads 4 (∑ p, post R z p * (left R p a * right R p b)) (pairDigit R z a b) := by
  have h := (five R z.1 a.1 b.1).pair (five R z.2 b.2 a.2)
  unfold localProduct at h
  rw [sum_mul_sum] at h
  rw [Fintype.sum_prod_type]
  refine Eq.mp (congrArg (fun v ↦ Leads 4 v (pairDigit R z a b)) ?_) h
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [post,left,right]
  ring

variable {m : ℕ}

def entries (z : Word m Out) (a b : Word m In) := ∏ i, pairDigit R (z i) (a i) (b i)

theorem paired_power (z : Word m Out) (a b : Word m In) :
    Leads (4*m) (∑ p, tensor (post R) z p * (tensor (left R) p a * tensor (right R) p b))
      (entries R z a b) := by
  have h := Leads.all (e := 4) (m := m)
    (p := fun i ↦ ∑ p, post R (z i) p * (left R p (a i) * right R p (b i)))
    (a := fun i ↦ pairDigit R (z i) (a i) (b i)) fun i ↦ paired R _ _ _
  rw [Fintype.prod_sum (κ := fun _ : Fin m ↦ Out)] at h
  simp only [prod_mul_distrib] at h
  exact h

variable {R}

def compute (A B : Buffer R m) :=
  let u := sweep (left R) m (fun a ↦ C (A a))
  let v := sweep (right R) m (fun b ↦ C (B b))
  sweep (post R) m (fun p ↦ u p * v p)

def sparse (A B : Buffer R m) (z : Word m Out) := (compute A B z).coeff (4*m)

theorem expanded (A B : Buffer R m) (z : Word m Out) :
    compute A B z = ∑ a, ∑ b, C (A a * B b) *
      ∑ p, tensor (post R) z p * (tensor (left R) p a * tensor (right R) p b) := by
  simp only [compute, sweep_spec, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro p _
  rw [map_mul]
  ring

theorem sparse_spec (A B : Buffer R m) (z : Word m Out) :
    sparse A B z = ∑ a, ∑ b, A a * B b * entries R z a b := by
  rw [sparse,expanded]
  simp only [finsetSum_coeff, coeff_C_mul, (paired_power R _ _ _).coefficient]

end SparseCounting.Short
