import SparseCounting.WideTrace
import SparseCounting.WideCycloSeparate

/-!
# Generating the interpolation constants

Partial products of linear factors are maintained by their coefficient
vectors. Each new factor uses at most three gates per coefficient.
All bounds start from a single available root, together with 0 and ±1.
-/

noncomputable section
open Finset Polynomial
namespace SparseCounting.Wide.Cyclo

variable {A : Type*} [CommRing A] {S : Set A} {f g z : A} {m n q b i k : ℕ}

theorem build_mul (hf : Builds S {f} m) (hg : Builds S {g} n) :
    Builds S {f*g} (m+n+1) :=
  (hf.join hg).chain (Builds.mul (.inl (.inl rfl)) (.inl (.inr rfl)))

theorem build_sub (hf : Builds S {f} m) (hg : Builds S {g} n) :
    Builds S {f-g} (m+n+2) :=
  (hf.join hg).chain (Builds.sub (.inl (.inl rfl)) (.inl (.inr rfl)))

theorem build_pow (hz : Ready S z) (n : ℕ) : Builds S {z^n} n := by
  induction n with
  | zero => rw [pow_zero]; exact Builds.single .one
  | succ n ih =>
    rw [pow_succ]
    exact build_mul ih (Builds.single (n := 0) hz)

theorem build_prod {ι : Type*} (s : Finset ι) (f : ι → A)
    (hf : ∀ i ∈ s, Builds S {f i} n) :
    Builds S {∏ i ∈ s, f i} (#s * (n+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Builds.single .one
  | @insert j s hj ih =>
    rw [prod_insert hj, card_insert_of_notMem hj, add_mul, one_mul]
    exact (build_mul (hf j (mem_insert_self _ _))
      (ih (fun i hi ↦ hf i (mem_insert_of_mem hi)))).weaken (by omega)

/-- A single root wire suffices to produce every power with cost at most q. -/
theorem build_periodic_pow (hz : Ready S z) (hq : 0 < q) (h : z^q = 1) (n : ℕ) :
    Builds S {z^n} q := by
  have he : z^n = z^(n%q) := by
    conv_lhs => rw [← Nat.mod_add_div n q, pow_add, pow_mul, h, one_pow, mul_one]
  rw [he]
  exact (build_pow hz _).weaken (Nat.mod_lt n hq).le

def coeffs (b : ℕ) (P : A[X]) := Set.range (fun k : Fin b ↦ P.coeff k.val)

theorem nodal_step {P : A[X]} (hz : Ready S z) (hp : Supplies S (coeffs b P)) :
    Builds S (coeffs b ((X-C z)*P)) (b*3) := by
  suffices Builds S (coeffs b ((X-C z)*P)) (Fintype.card (Fin b)*3) by
    simpa only [Fintype.card_fin] using this
  refine Builds.table (fun k : Fin b ↦ ((X-C z)*P).coeff k.val) fun k ↦ ?_
  rw [sub_mul, coeff_sub, coeff_C_mul]
  have hp' (n : ℕ) (hn : n < b) : Ready S (P.coeff n) := hp _ ⟨⟨n, hn⟩, rfl⟩
  have hx : Ready S ((X * P).coeff k.val) := by
    obtain ⟨k, hk⟩ := k
    cases k with
    | zero => rw [coeff_X_mul_zero]; exact .zero
    | succ k => rw [coeff_X_mul]; exact hp' k (by omega)
  exact build_sub (Builds.single (n := 0) hx) (Builds.mul hz (hp' k.val k.isLt))

theorem nodal_build (hz : Ready S z) (b : ℕ) (s : Finset ℕ) (hs : s ⊆ range q) :
    Builds S (coeffs b (Lagrange.nodal s (fun i ↦ z^i))) (#s * (q + b*3)) := by
  induction s using Finset.induction_on with
  | empty =>
    apply Builds.wire
    rintro _ ⟨i,rfl⟩
    simp only [Lagrange.nodal, prod_empty, coeff_one]
    split
    · exact .one
    · exact .zero
  | @insert j s hj ih =>
    have hj' := mem_range.mp (hs (mem_insert_self j s))
    have hs' : s ⊆ range q := (subset_insert j s).trans hs
    have h := (ih hs').join ((build_pow hz j).weaken hj'.le)
    have he : Lagrange.nodal (insert j s) (fun i ↦ z^i) =
        (X-C (z^j)) * Lagrange.nodal s (fun i ↦ z^i) := by
      rw [Lagrange.nodal, prod_insert hj, Lagrange.nodal]
    rw [he, card_insert_of_notMem hj, add_mul, one_mul, ← add_assoc]
    exact h.chain (nodal_step (.inl (.inr rfl)) (fun _ hx ↦ .inl (.inl hx)))

def coeffCost (q : ℕ) := 6*q^2 + 4*q + 2

/-- Cost of a coefficient of the integral interpolation matrix, starting
only from ζ, with no assumptions about invertibility in the ring. -/
theorem basis_build (hz : Ready S z) (hb : b ≤ q) (hi : i < b) (hk : k < b) :
    Builds S {(basis q b z i).coeff k} (coeffCost q) := by
  let s := (range q).erase i \ (range b).erase i
  have hs : s ⊆ range q := sdiff_subset.trans (erase_subset _ _)
  have hs' : #s ≤ q := (card_le_card hs).trans_eq (card_range q)
  have ht : (range b).erase i ⊆ range q := (erase_subset _ _).trans (range_mono hb)
  have ht' : #((range b).erase i) ≤ q := (card_le_card ht).trans_eq (card_range q)
  have hpow := (build_pow hz i).weaken (hi.le.trans hb)
  have hprod := build_prod s (fun j ↦ z^i - z^j) (fun j hj ↦
    build_sub hpow ((build_pow hz j).weaken (mem_range.mp (hs hj)).le))
  have h₁ := build_mul hpow (hprod.weaken (Nat.mul_le_mul_right _ hs'))
  have h₂ := (nodal_build hz b _ ht).weaken (Nat.mul_le_mul ht'
    (Nat.add_le_add_left (Nat.mul_le_mul_right 3 hb) q))
  rw [basis, coeff_C_mul]
  refine (build_mul h₁ (h₂.read ?_)).weaken (by unfold coeffCost; exact le_of_eq (by ring))
  rintro _ rfl
  exact .inl ⟨⟨k,hk⟩,rfl⟩

end SparseCounting.Wide.Cyclo
