import SparseCounting.ShortCube
import Mathlib.Algebra.Polynomial.Div

/-!
# Five products for one sparse digit

The inputs have four entries apiece and the output has five. At a
hole we compute a two-term dot product. At either tag we use only
the inner digit zero. The coefficients below degree two vanish. All the
signs are retained over the coefficient ring. Only the digit labels
are elements of the binary field.
-/

noncomputable section
open Finset Polynomial
namespace SparseCounting.Short

abbrev Cell := F × F
abbrev Slot := Option Cell

theorem two_sum {α : Type*} [AddCommMonoid α] (f : F → α) :
    ∑ i, f i = f 0 + f 1 := Fin.sum_univ_two f

theorem four_sum {α : Type*} [AddCommMonoid α] (f : Cell → α) :
    ∑ i, f i = f (0,0) + f (0,1) + (f (1,0) + f (1,1)) := by
  rw [Fintype.sum_prod_type]
  simp only [two_sum]

def first : Option F → F → Cell
  | none, k => (0,k)
  | some a, _ => (1,a)

def tag (z : Slot) := z.map Prod.fst
def col (z : Slot) := (z.map Prod.snd).getD 0

variable (R : Type*) [CommRing R]

def digit (z : Slot) (a b : Cell) : R :=
  ∑ k : F, if (tag z = none ∨ k = 0) ∧ first (tag z) k = a ∧ (k,col z) = b
    then 1 else 0

def unitAt (a : Cell) (i j : F) : Polynomial R := if (i,j) = a then 1 else 0

def U (p : Slot) (a : Cell) : Polynomial R :=
  let u := unitAt R a 1 0
  let v := unitAt R a 1 1
  match p with
  | none => u + v
  | some (i,j) =>
    if i = 0 then (if j = 0 then u + X^2 * unitAt R a 0 0 else v)
    else if j = 0 then u - X * unitAt R a 0 1 else v + X * unitAt R a 0 1

def V (p : Slot) (b : Cell) : Polynomial R :=
  let c := unitAt R b 0 0
  let d := unitAt R b 1 0
  let e := unitAt R b 0 1
  match p with
  | none => c + e
  | some (i,j) =>
    if i = 0 then (if j = 0 then c else c - X * d)
    else if j = 0 then e else e + X * d

def D (z p : Slot) : Polynomial R :=
  match z with
  | none => if p = none then -1 else 1
  | some s => if p = some s.swap then X^2 else 0

def localProduct (z : Slot) (a b : Cell) := ∑ p, D R z p * (U R p a * V R p b)

variable {R}

def Leads (d : ℕ) (p : Polynomial R) (c : R) := ∃ q : Polynomial R, p = X^d * (C c + X*q)

theorem Leads.coefficient {d : ℕ} {p : Polynomial R} {c : R} (h : Leads d p c) : p.coeff d = c := by
  obtain ⟨q,rfl⟩ := h
  rw [coeff_X_pow_mul']
  simp

theorem Leads.pair {d e : ℕ} {p q : Polynomial R} {a b : R}
    (hp : Leads d p a) (hq : Leads e q b) : Leads (d+e) (p*q) (a*b) := by
  obtain ⟨s,rfl⟩ := hp
  obtain ⟨t,rfl⟩ := hq
  refine ⟨C a*t + C b*s + X*s*t, ?_⟩
  rw [map_mul, pow_add]
  ring

theorem Leads.all {m e : ℕ} {p : Fin m → Polynomial R} {a : Fin m → R}
    (h : ∀ i, Leads e (p i) (a i)) : Leads (e*m) (∏ i, p i) (∏ i, a i) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, show e*(m+1) = e+e*m by ring]
    exact (h 0).pair (ih (p := fun i ↦ p i.succ) (a := fun i ↦ a i.succ) fun i ↦ h i.succ)

variable (R)

theorem hole_digit (a b : Cell) :
    C (digit R none a b) =
    unitAt R a 0 0 * unitAt R b 0 0 + unitAt R a 0 1 * unitAt R b 1 0 := by
  simp [digit,two_sum,first,tag,col,unitAt,ite_and,apply_ite C]
  split_ifs <;> rfl

theorem tag_digit (i j : F) (a b : Cell) :
    C (digit R (some (i,j)) a b) = unitAt R a 1 i * unitAt R b 0 j := by
  simp [digit,first,tag,col,unitAt,ite_and,apply_ite C]
  split_ifs <;> rfl

theorem five (z : Slot) (a b : Cell) : Leads 2 (localProduct R z a b) (digit R z a b) := by
  cases z with
  | none =>
    refine ⟨0, ?_⟩
    rw [hole_digit, localProduct, Fintype.sum_option, four_sum]
    simp only [D, U, V, ite_true, reduceCtorEq, ite_false, one_ne_zero]
    ring
  | some p =>
    have he : localProduct R (some p) a b = X^2 * (U R (some p.swap) a * V R (some p.swap) b) := by
      simp [localProduct,D,ite_mul]
    obtain ⟨i,j⟩ := p
    unfold Leads
    rw [he, tag_digit]
    have hf : ∀ x : F, x = 0 ∨ x = 1 := by decide
    rcases hf i with rfl|rfl <;> rcases hf j with rfl|rfl <;> simp only [Prod.swap_prod_mk,U,V,ite_true,
      one_ne_zero,ite_false]
    · exact ⟨X * unitAt R a 0 0 * unitAt R b 0 0, by ring⟩
    · exact ⟨-(unitAt R a 0 1 * unitAt R b 0 1), by ring⟩
    · exact ⟨-(unitAt R a 1 1 * unitAt R b 1 0), by ring⟩
    · exact ⟨unitAt R a 1 1 * unitAt R b 1 0 + unitAt R a 0 1 * unitAt R b 0 1 +
        X * unitAt R a 0 1 * unitAt R b 1 0, by ring⟩

end SparseCounting.Short
