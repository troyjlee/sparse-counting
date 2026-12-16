import SparseCounting.WideRead
import SparseCounting.WideTrace

/-!
# Cyclic convolution in the cyclotomic quotient

A wire of the extension circuit has q base-ring wires. No choice of
representative or division is needed. Each addition takes q gates,
and each product takes at most 2q² gates.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Cyclo

variable {R : Type*} [CommRing R] {q : ℕ} [NeZero q]

def spike (i : Fin q) (c : R) : Fin q → R := fun j ↦ if j = i then c else 0

omit [NeZero q] in
theorem value_spike (i : Fin q) (c : R) :
    value (spike i c) = embed R q c * zeta R q ^ i.val := by
  unfold value
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp only [spike,ite_true]
  intro j _ h
  simp [spike,h]

theorem value_zero_spike (c : R) :
    value (spike (0 : Fin q) c) = embed R q c := by
  rw [value_spike, Fin.val_zero, pow_zero, mul_one]

omit [NeZero q] in
theorem value_add (u v : Fin q → R) : value (u+v) = value u + value v := by
  simp only [value,Pi.add_apply,map_add,add_mul,sum_add_distrib]

def cyc (u v : Fin q → R) : Fin q → R :=
  fun i ↦ ∑ j, u j * v (i-j)

theorem zeta_mod (i : ℕ) : zeta R q ^ (i%q) = zeta R q ^ i := by
  nth_rw 2 [← Nat.mod_add_div i q]
  rw [pow_add,pow_mul,zeta_pow R (NeZero.pos _), one_pow, mul_one]

theorem value_cyc (u v : Fin q → R) : value (cyc u v) = value u * value v := by
  simp only [value,cyc,map_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ (fun j ↦ ?_)
  change embed R q (u i * v (j-i)) * zeta R q ^ j.val =
    embed R q (u i) * zeta R q ^ i.val * (embed R q (v (j-i)) * zeta R q ^ (j-i).val)
  have he : zeta R q ^ j.val = zeta R q ^ i.val * zeta R q ^ (j-i).val := by
    rw [← pow_add, ← zeta_mod (i.val+(j-i).val), ← Fin.val_add, add_sub_cancel]
  rw [he,map_mul]
  ring

variable {S : Set R} {u v : Fin q → R}

omit [NeZero q] in
theorem add_gates (hu : ∀ i, Ready S (u i)) (hv : ∀ i, Ready S (v i)) :
    Builds S (Set.range (u+v)) (2*q^2) := by
  refine (Builds.table (n := 1) (u+v) (fun i ↦ Builds.add (hu i) (hv i))).weaken ?_
  rw [Fintype.card_fin]
  have := Nat.le_self_pow (by decide : 2 ≠ 0) q
  omega

omit [NeZero q] in
theorem mul_gates (hu : ∀ i, Ready S (u i)) (hv : ∀ i, Ready S (v i)) :
    Builds S (Set.range (cyc u v)) (2*q^2) := by
  refine (Builds.table (n := Fintype.card (Fin q) * (1+1)) (cyc u v) (fun i ↦
    Builds.sum (fun j ↦ u j * v (i-j)) (fun j ↦ Builds.mul (hu j) (hv _)))).weaken ?_
  rw [Fintype.card_fin]
  exact le_of_eq (by ring)

end SparseCounting.Wide.Cyclo
