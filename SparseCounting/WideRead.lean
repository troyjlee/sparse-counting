import SparseCounting.WideCycloIntegral

/-!
# Reading scalars from cyclic coordinates

Any length-q vector representing a scalar in the cyclotomic quotient
recovers it by subtracting two entries. The representation may be
redundant. This works even if the characteristic divides q.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Cyclo
open Polynomial (C X cyclotomic)

variable {R : Type*} [CommRing R] {q : ℕ}

def embed (R : Type*) [CommRing R] (q : ℕ) : R →+* Ext R q :=
  AdjoinRoot.of (cyclotomic q R)

def value (v : Fin q → R) : Ext R q :=
  ∑ i, embed R q (v i) * zeta R q ^ i.val

def residue (q : ℕ) : Polynomial R →ₗ[R] R :=
  Polynomial.lsum fun i ↦ if i % q = 0 then LinearMap.id else 0

theorem residue_term (q i : ℕ) (c : R) :
    residue q (C c * X^i) = if i % q = 0 then c else 0 := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, residue, Polynomial.lsum_apply,
      Polynomial.sum_monomial_index]
  · split <;> rfl
  · exact LinearMap.map_zero _

theorem residue_period (q : ℕ) (P : Polynomial R) :
    residue q ((X^q-1) * P) = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, map_add, hP,hQ,add_zero]
  | monomial i c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, sub_mul,one_mul,
      show X^q * (C c * X^i) = C c * X^(i+q) by rw [pow_add]; ring,
      map_sub, residue_term, residue_term, Nat.add_mod_right, sub_self]

theorem residue_read (h : 0 < q) (l : ℕ) (hl : 0 < l) (hlt : l < q)
    (v : Fin q → R) :
    residue q ((1 - X^l) * ∑ i : Fin q, C (v i) * X^i.val) =
      v ⟨0,h⟩ - v ⟨q-l,by omega⟩ := by
  rw [sub_mul,one_mul,map_sub,Finset.mul_sum,map_sum,map_sum]
  congr 1
  · rw [Finset.sum_eq_single_of_mem (⟨0,h⟩ : Fin q) (mem_univ _)]
    · rw [residue_term,ite_eq_left (Nat.zero_mod q)]
    intro i _ hi
    rw [residue_term,Nat.mod_eq_of_lt i.isLt,ite_eq_right (fun e ↦ hi (Fin.ext e))]
  · have he' (i : Fin q) : (i.val + l) % q = 0 ↔ i.val = q - l := by
      by_cases ht : i.val+l < q
      · rw [Nat.mod_eq_of_lt ht]; omega
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
    have ht (i : Fin q) : X^l * (C (v i) * X^i.val) = C (v i) * X^(i.val+l) := by
      rw [pow_add]; ring
    simp_rw [ht, residue_term, he']
    rw [Finset.sum_eq_single_of_mem (⟨q-l,by omega⟩ : Fin q) (mem_univ _)]
    · exact ite_eq_left rfl
    intro i _ hi
    exact ite_eq_right (fun e ↦ hi (Fin.ext e))

theorem read_scalar {p k : ℕ} (hp : p.Prime) (v : Fin (p^(k+1)) → R) {x : R}
    (hv : value v = embed R (p^(k+1)) x) :
    v ⟨0, pow_pos hp.pos _⟩ -
      v ⟨p^(k+1) - p^k, Nat.sub_lt (pow_pos hp.pos _) (pow_pos hp.pos _)⟩ = x := by
  let : Fact p.Prime := ⟨hp⟩
  let q := p^(k+1)
  let P := ∑ i : Fin q, C (v i) * X^i.val
  have h : AdjoinRoot.mk (cyclotomic q R) (P-C x) = 0 := by
    rw [map_sub, sub_eq_zero]
    simpa only [P,map_sum,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,
      value,embed,zeta] using hv
  obtain ⟨d,hd⟩ := AdjoinRoot.mk_eq_zero.mp h
  have he : (1-X^p^k) * (P-C x) = -((X^q-1)*d) := by
    rw [hd,← Polynomial.cyclotomic_prime_pow_mul_X_pow_sub_one R p k]; ring
  have he' := congrArg (residue q) he
  have hl : p^k < q := pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self _)
  rw [mul_sub,map_sub,map_neg,residue_period,neg_zero,
    residue_read (pow_pos hp.pos _) _ (pow_pos hp.pos _) hl,sub_eq_zero] at he'
  rw [he', sub_mul, one_mul, mul_comm _ (C x), map_sub,residue_term, Nat.mod_eq_of_lt hl,
    ite_eq_right (pow_pos hp.pos k).ne', sub_zero]
  simpa using residue_term q 0 x

end SparseCounting.Wide.Cyclo
