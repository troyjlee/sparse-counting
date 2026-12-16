import SparseCounting.WideCyclo

/-!
# Integral interpolation and change of coefficients

The characteristic-zero cyclotomic quotient is a domain. We transport
identities for individual monomials from this quotient to any commutative
ring, allowing the nodes to coincide and the integer scale to vanish.
-/

noncomputable section
open Finset Polynomial
namespace SparseCounting.Wide.Cyclo

abbrev Ext (R : Type*) [CommRing R] (q : ℕ) := AdjoinRoot (cyclotomic q R)

def zeta (R : Type*) [CommRing R] (q : ℕ) : Ext R q := AdjoinRoot.root (cyclotomic q R)

variable {q b i : ℕ}

theorem domain (hq : 0 < q) : IsDomain (Ext ℤ q) :=
  AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible hq).prime

theorem zeta_primitive (hq : 0 < q) : IsPrimitiveRoot (zeta ℤ q) q := by
  let := domain hq
  have inj := AdjoinRoot.of.injective_of_monic_of_degree_pos (cyclotomic.monic q ℤ)
    (by rw [degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.mpr hq))
  let : NeZero q := ⟨hq.ne'⟩
  let : NeZero (q : Ext ℤ q) := NeZero.nat_of_injective inj
  apply isRoot_cyclotomic_iff.mp
  simpa only [zeta, map_cyclotomic] using AdjoinRoot.isRoot_root (cyclotomic q ℤ)

theorem map_basis {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (z : A)
    (q b i : ℕ) : (basis q b z i).map φ = basis q b (φ z) i := by
  simp only [basis, Lagrange.nodal, Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, _root_.map_mul, _root_.map_pow, _root_.map_sub,
    _root_.map_prod]

variable (R : Type*) [CommRing R]

def change (q : ℕ) : Ext ℤ q →+* Ext R q :=
  AdjoinRoot.map (Int.castRingHom R) _ _ (by rw [map_cyclotomic])

theorem change_zeta (q : ℕ) : change R q (zeta ℤ q) = zeta R q :=
  AdjoinRoot.map_root _ _ _ _

theorem zeta_pow (hq : 0 < q) : (zeta R q)^q = 1 := by
  simpa only [_root_.map_pow, _root_.map_one, change_zeta] using
    congrArg (change R q) (zeta_primitive hq).pow_eq_one

theorem sum_powers (hi : 0 < i) (hi' : i < q) :
    ∑ j ∈ range q, (zeta R q^j)^i = 0 := by
  have hq := hi.trans hi'
  let := domain hq
  simpa only [_root_.map_sum, _root_.map_pow, _root_.map_zero, change_zeta] using
    congrArg (change R q) (powers_domain (zeta_primitive hq) hi hi')

theorem interpolate_power (hi : i < b) (hb : b ≤ q) :
    ∑ j ∈ range b, C ((zeta R q^j)^i) * basis q b (zeta R q) j =
      C (q : Ext R q) * X^i := by
  have hq : 0 < q := by omega
  let := domain hq
  have h := interpolate_domain (zeta_primitive hq) hb (X^i) (by simpa using hi)
  simpa only [eval_X_pow, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, map_basis, change_zeta, _root_.map_pow,
    _root_.map_natCast (change R q)] using congrArg (Polynomial.map (change R q)) h

end SparseCounting.Wide.Cyclo
