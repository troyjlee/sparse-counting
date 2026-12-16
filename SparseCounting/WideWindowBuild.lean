import SparseCounting.WideWindowSector
import SparseCounting.WideCycloBuild

/-!
# Generating coefficients of the finite window transforms

Starting with a parameter wire, the input transform needs only a
subtraction, a multiplication and an addition. Recovering one output
entry takes the sum of c coefficients and at most c subtractions.
-/

noncomputable section
open Finset Polynomial
namespace SparseCounting.Wide.Window.Sector
open Cyclo

variable {R : Type*} [CommRing R] {S : Set R} {a b c l d : ℕ}

theorem unit_ready (x i : Fin a) : Ready S (unit R x i) := by
  unfold unit
  split
  · exact .one
  · exact .zero

theorem cell_ready (h i : Fin c) (x j : Fin a) : Ready S (cell R h x i j) := by
  unfold cell
  split
  · exact unit_ready x j
  · exact .zero

theorem poly_ready {v : Vec R a} (hv : ∀ i, Ready S (v i)) (k : ℕ) :
    Ready S ((poly v).coeff k) := by
  classical
  by_cases h : k < a
  · rw [poly,ofFn_coeff_eq_val_of_lt v h]
    exact hv _
  · rw [poly,ofFn_coeff_eq_zero_of_ge v (le_of_not_gt h)]
    exact .zero

theorem table_ready {x : Rows R c a} (hx : ∀ i j, Ready S (x i j)) (j k : ℕ) :
    Ready S ((table x j).coeff k) := by
  unfold table
  split
  · exact poly_ready (hx _) _
  · rw [coeff_zero]
    exact .zero

theorem shift_ready {p : R[X]} (hp : ∀ k, Ready S (p.coeff k)) (j k : ℕ) :
    Ready S ((X^j * p).coeff k) := by
  rw [coeff_X_pow_mul']
  split
  · exact hp _
  · exact .zero

theorem aggregate_build {W : ℕ → R[X]} (hw : ∀ i j, Ready S ((W i).coeff j))
    (c k : ℕ) : Builds S {(aggregate c W).coeff k} c := by
  rw [aggregate,finsetSum_coeff,
    ← Fin.sum_univ_eq_sum_range (fun j : ℕ => ((X : R[X])^j * W j).coeff k) c]
  have h := Builds.sum (n := 0) (S := S)
    (fun i : Fin c => (X^i.val * W i.val).coeff k)
    (fun i => Builds.single (shift_ready (hw i.val) i.val k))
  rw [Fintype.card_fin,zero_add,mul_one] at h
  exact h

theorem recover_build {W : ℕ → R[X]} (hw : ∀ i j, Ready S ((W i).coeff j))
    (c l j k : ℕ) : Builds S {recover c l W j k} (c+2*j) := by
  induction j generalizing k with
  | zero =>
    rw [recover]
    split
    · exact aggregate_build hw c k
    · exact Builds.single .zero
  | succ j ih =>
    rw [recover]
    exact (build_sub (ih (k+1)) (Builds.single (n := 0) (hw j (k+1)))).weaken
      (by omega)

theorem encode_build {r : R} {P : ℕ → R[X]} {Q : R[X]} {q : ℕ}
    (hr : Builds S {r} q) (hp : ∀ i j, Ready S ((P i).coeff j))
    (hQ : ∀ j, Ready S (Q.coeff j)) (b j k : ℕ) :
    Builds S {(encode b r P Q j).coeff k} (q+4) := by
  have h1 : Ready S ((X * P (j+1)).coeff k) := by
    simpa only [pow_one] using shift_ready (hp (j+1)) 1 k
  have h2 : Ready S ((X^b * C (Q.coeff j)).coeff k) := by
    apply shift_ready
    intro i
    rw [coeff_C]
    split
    · exact hQ _
    · exact .zero
  rw [encode,coeff_add,coeff_sub,coeff_C_mul]
  have h := (Builds.sub (hp j k) h1).join (build_mul hr (Builds.single (n := 0) h2))
  exact (h.chain (Builds.add (.inl (.inl rfl)) (.inl (.inr rfl)))).weaken (by omega)

end SparseCounting.Wide.Window.Sector
