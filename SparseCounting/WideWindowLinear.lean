import SparseCounting.WideWindowPair

/-!
# Linear input and output maps for window recovery

Positions outside the finite tables are filled with zero. Only the
specified source outputs contribute to recovery.
-/

noncomputable section
open Finset Polynomial
namespace SparseCounting.Wide.Window

variable {R : Type*} [CommRing R] {c l n b d v : ℕ}

def table (x : Fin n → Vec R b) (j : ℕ) : R[X] :=
  if hj : j < n then poly (x ⟨j,hj⟩) else 0

theorem table_at (x : Fin n → Vec R b) (i : Fin n) :
    table x i.val = poly (x i) := by simp [table]

theorem table_length (hb : 0 < b) (x : Fin n → Vec R b) (j : ℕ) :
    (table x j).natDegree < b := by
  unfold table
  split
  · exact poly_length hb _
  · simpa using hb

theorem table_add (x y : Fin n → Vec R b) : table (x+y) = table x + table y := by
  funext i
  simp only [table,Pi.add_apply]
  split <;> simp only [poly_add,add_zero]

theorem table_smul (s : R) (x : Fin n → Vec R b) : table (s • x) = s • table x := by
  funext i
  simp only [table,Pi.smul_apply]
  split <;> simp only [poly_smul,smul_zero]

variable {U W : ℕ → R[X]}

theorem aggregate_congr (h : ∀ j < c, U j = W j) : aggregate c U = aggregate c W := by
  refine sum_congr rfl ?_
  intro j hj
  rw [h j (mem_range.mp hj)]

theorem recover_congr (h : ∀ j < c, U j = W j) {j : ℕ} (hj : j ≤ c) (k : ℕ) :
    recover c l U j k = recover c l W j k := by
  induction j generalizing k with
  | zero => rw [recover,recover,aggregate_congr h]
  | succ j ih => rw [recover,recover,ih (by omega), h j (by omega)]

theorem aggregate_add (c : ℕ) (U W : ℕ → R[X]) :
    aggregate c (U+W) = aggregate c U + aggregate c W := by
  simp only [aggregate,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem aggregate_smul (c : ℕ) (s : R) (W : ℕ → R[X]) :
    aggregate c (s • W) = s • aggregate c W := by
  simp only [aggregate,Pi.smul_apply,mul_smul_comm,Finset.smul_sum]

theorem recover_add (c l : ℕ) (U W : ℕ → R[X]) (j k : ℕ) :
    recover c l (U+W) j k = recover c l U j k + recover c l W j k := by
  induction j generalizing k with
  | zero =>
    simp only [recover,aggregate_add,coeff_add]
    split <;> simp
  | succ j ih =>
    simp only [recover,ih,Pi.add_apply,coeff_add]
    ring

theorem recover_smul (c l : ℕ) (s : R) (W : ℕ → R[X]) (j k : ℕ) :
    recover c l (s • W) j k = s * recover c l W j k := by
  induction j generalizing k with
  | zero =>
    simp only [recover,aggregate_smul,coeff_smul,smul_eq_mul]
    split <;> simp
  | succ j ih =>
    simp only [recover,ih,Pi.smul_apply,coeff_smul,smul_eq_mul,mul_sub]

theorem encode_add (b : ℕ) (e : R) (P U : ℕ → R[X]) (Q W : R[X]) (j : ℕ) :
    encode b e (P+U) (Q+W) j = encode b e P Q j + encode b e U W j := by
  simp only [encode,Pi.add_apply,coeff_add,map_add]
  ring

theorem encode_smul (b : ℕ) (e s : R) (P : ℕ → R[X]) (Q : R[X]) (j : ℕ) :
    encode b e (s • P) (s • Q) j = s • encode b e P Q j := by
  simp only [encode,Pi.smul_apply,smul_eq_C_mul,coeff_C_mul,map_mul]
  ring

abbrev Rows (R : Type*) (c b : ℕ) := Fin c → Vec R b

/-- The P and Q inputs give exactly c operands of length b+1. -/
def enc (e : R) : (Rows R (c+1) b × Vec R d) →ₗ[R] Rows R c (b+1) where
  toFun u := fun i ↦ toFn _ (encode b e (table u.1) (poly u.2) i.val)
  map_add' x y := by
    funext i
    simp only [Prod.fst_add,Prod.snd_add,table_add,poly_add,encode_add,map_add,Pi.add_apply]
  map_smul' s x := by
    funext i
    simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,table_smul,poly_smul,
      encode_smul,map_smul,Pi.smul_apply]

/-- The telescoping recovery is linear in the c source outputs.
The parameter t is applied only to the switched window. -/
def dec (t : R) : Rows R c d →ₗ[R] (Rows R (c+1) l × Vec R v) where
  toFun w := (fun j k ↦ recover c l (table w) j.val k.val,
    fun k ↦ t * (aggregate c (table w)).coeff (l+k.val))
  map_add' x y := by
    apply Prod.ext
    · funext j k
      simp only [table_add,recover_add,Prod.fst_add,Pi.add_apply]
    · funext k
      simp only [table_add,aggregate_add,coeff_add,mul_add,Prod.snd_add,Pi.add_apply]
  map_smul' s x := by
    apply Prod.ext
    · funext j k
      simp only [RingHom.id_apply,table_smul,recover_smul,Prod.smul_fst,Pi.smul_apply,smul_eq_mul]
    · funext k
      simp only [RingHom.id_apply,table_smul,aggregate_smul,coeff_smul,Prod.smul_snd,
        Pi.smul_apply,smul_eq_mul]
      ring

end SparseCounting.Wide.Window
