import SparseCounting.WideWindowLinear

/-!
# Finite unequal-window degeneration

The input map is linear at every parameter. Each source product uses
the same left operand. The linear output map recovers c+1 ordinary
products and one middle product. The contracted map is affine in the
parameter, with error independent of it, including in finite rings.
-/

noncomputable section
open Polynomial
namespace SparseCounting.Wide.Window

abbrev copies (a b v : ℕ) := a+b-1+v

abbrev Inputs (R : Type*) (a b v : ℕ) :=
  Rows R (copies a b v + 1) b × Vec R (a+v-1)

abbrev Outputs (R : Type*) (a b v : ℕ) :=
  Rows R (copies a b v + 1) (a+b-1) × Vec R v

variable {R : Type*} [CommRing R] {a b c v : ℕ}

def source (u : Vec R a) (x : Rows R c b) : Rows R c (a+b-1) :=
  fun j ↦ mul u (x j)

def target (u : Vec R a) (x : Inputs R a b v) : Outputs R a b v :=
  (source u x.1, switched u x.2)

def residual (u : Vec R a) (x : Inputs R a b v) : Outputs R a b v :=
  (fun j k ↦ noise b (a+b-1) (poly u) (poly x.2) j.val k.val, 0)

theorem source_agrees (ha : 0 < a) (hb : 0 < b) (e : R)
    (u : Vec R a) (x : Inputs R a b v) :
    ∀ j < copies a b v, table (source u (enc e x)) j =
      run b e (poly u) (table x.1) (poly x.2) j := by
  intro j hj
  rw [table,dite_eq_left hj]
  change poly (toFn _ (poly u *
    poly (toFn (b+1) (encode b e (table x.1) (poly x.2) j)))) = _
  have hy := encoded_length (j := j) e (poly x.2)
    (table_length hb x.1 _) (table_length hb x.1 _)
  rw [poly_read hy, poly_read (product_length (poly_length ha u) hy)]
  rfl

theorem decode_first (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    (e : R) (u : Vec R a) (x : Inputs R a b v)
    (j : Fin (copies a b v + 1)) (k : Fin (a+b-1)) :
    recover (copies a b v) (a+b-1) (table (source u (enc e x))) j.val k.val =
      mul u (x.1 j) k + e * noise b (a+b-1) (poly u) (poly x.2) j.val k.val := by
  have hq : (poly x.2).natDegree < copies a b v :=
    (poly_length (by omega) x.2).trans_le (by unfold copies; omega)
  rw [recover_congr (source_agrees ha hb e u x) (Nat.le_of_lt_succ j.isLt),
    recover_eq _ _ _ _ _ hq (product_length (poly_length ha u) (table_length hb _ _))
      (by unfold copies; omega), table_at]
  rfl

theorem decode_second (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    {e t : R} (he : t*e = 1) (u : Vec R a) (x : Inputs R a b v) (k : Fin v) :
    t * (aggregate (copies a b v) (table (source u (enc e x)))).coeff (a+b-1+k.val) =
      switched u x.2 k := by
  have hq : (poly x.2).natDegree < copies a b v :=
    (poly_length (by omega) x.2).trans_le (by unfold copies; omega)
  rw [aggregate_congr (source_agrees ha hb e u x),
    middle_eq _ _ _ _ _ hq (product_length (poly_length ha u) (table_length hb _ _)) _
      (by unfold copies; omega) (by omega), ← mul_assoc, he, one_mul,
    show a+b-1-b = a-1 by omega]
  rfl

/-- One fixed pair of linear substitutions implements the degree-one
degeneration. The parameter and its inverse can be supplied as elements
of the coefficient ring without equipping the ring with division. -/
theorem degeneration (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) {e t : R}
    (he : t*e = 1) (u : Vec R a) (x : Inputs R a b v) :
    dec t (source u (enc e x)) = target u x + e • residual u x := by
  apply Prod.ext
  · funext j k
    exact decode_first ha hb hv e u x j k
  · funext k
    simp only [target,residual,Prod.snd_add,Prod.smul_snd,smul_zero,add_zero]
    exact decode_second ha hb hv he u x k

end SparseCounting.Wide.Window
