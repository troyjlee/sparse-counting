import SparseCounting.WideWindowSector
import SparseCounting.WideWindowPower

/-!
# The coefficient identity for an arbitrary child word

Only the input transform sees the first label. Only the output
transform sees the second label. The shared coordinate appears solely
in the multiplication tensor of the parent. A single evaluation
parameter suffices across every digit of the word.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window.Step
open Cyclo

variable (e : Step) {R : Type*} [CommRing R]

def inWeight (r : R) (i : e.Index) (y : Fin (e.inDim i))
    (h : Fin e.c) (k : Fin (e.b+1)) : R :=
  enc r (e.feed R i y) h k

def outWeight (t : R) (j : e.Index) (z : Fin (e.outDim j))
    (h : Fin e.c) (l : Fin (e.a+(e.b+1)-1)) : R :=
  e.probe R j z (dec t (Sector.cell R h l))

def entry (r t : R) (i j : e.Index) (x : Fin e.a)
    (y : Fin (e.inDim i)) (z : Fin (e.outDim j)) : R :=
  ∑ h : Fin e.c, ∑ k : Fin (e.b+1), e.inWeight r i y h k *
    e.outWeight t j z h ⟨x.val+k.val,by omega⟩

theorem entry_eq (r t : R) (i j : e.Index) (x : Fin e.a)
    (y : Fin (e.inDim i)) (z : Fin (e.outDim j)) :
    e.entry r t i j x y z =
      e.probe R j z (dec t (source (Sector.unit R x) (enc r (e.feed R i y)))) := by
  rw [Sector.source_eq]
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

variable (R) {m q : ℕ}

/-- Unshared coordinates along a word. -/
abbrev Ys (i : Fin m → e.Index) := (d : Fin m) → Fin (e.inDim (i d))
abbrev Zs (i : Fin m → e.Index) := (d : Fin m) → Fin (e.outDim (i d))

def product (i j : Fin m → e.Index) (x : Fin m → Fin e.a)
    (y : e.Ys i) (z : e.Zs j) : R :=
  ∏ d : Fin m, e.raw R (i d) (x d) (y d).val (z d).val

def evaluated (hq : 0 < q) (t : ℕ) (i j : Fin m → e.Index) (x : Fin m → Fin e.a)
    (y : e.Ys i) (z : e.Zs j) : Ext R q :=
  ∏ d : Fin m, e.entry (zeta R q^t) (↑(node R hq t)⁻¹ : Ext R q)
    (i d) (j d) (x d) (y d) (z d)

theorem word_sum (hm : m < q) (i j : Fin m → e.Index) (x : Fin m → Fin e.a)
    (y : e.Ys i) (z : e.Zs j) :
    (∑ t : Fin q, e.evaluated R (Nat.zero_lt_of_lt hm) t.val i j x y z) =
      if i=j then (q : Ext R q) * e.product (Ext R q) i j x y z else 0 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun t => e.evaluated R (Nat.zero_lt_of_lt hm) t i j x y z)]
  unfold evaluated
  simp_rw [entry_eq]
  rw [powered e.ha e.hb e.hv hm (fun d => Sector.unit (Ext R q) (x d))
    (fun d => e.feed (Ext R q) (i d) (y d)) (fun d => e.probe (Ext R q) (j d) (z d))]
  simp_rw [coefficient]
  by_cases h : i=j
  · subst j
    simp [product]
  · rw [ite_eq_right h]
    obtain ⟨d,hd⟩ := not_forall.mp (fun hh => h (funext hh))
    rw [prod_eq_zero (mem_univ d) (ite_eq_right hd),mul_zero]

end SparseCounting.Wide.Window.Step
