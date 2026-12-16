import SparseCounting.ShortRoute

/-!
# Encoding a dense block

Each covered subcube contributes one representative per label. Put
data only on those representatives in the inner coordinates. The
opposite input uses the same global projection on all coordinates.
-/

noncomputable section
open Finset
namespace SparseCounting.Short

variable {m r c : ℕ}

open scoped Classical in
def rep (P : Rows m r) (T : Finset (Fin m)) (y : Vec r) : Vec m :=
  if h : ∃ x ∈ cube T, label P x = y then h.choose else 0

theorem rep_spec {P : Rows m r} {T : Finset (Fin m)} (h : Covers P T) (y : Vec r) :
    rep P T y ∈ cube T ∧ label P (rep P T y) = y := by
  rw [rep,dite_eq_left (h y)]
  exact (h y).choose_spec

theorem compress {R : Type*} [AddCommMonoid R] {P : Rows m r} {T : Finset (Fin m)} (h : Covers P T) (f : Vec r → R) :
    (∑ k ∈ cube T, if rep P T (label P k) = k then f (label P k) else 0) = ∑ y, f y := by
  have hi : Function.Injective (rep P T) := Function.LeftInverse.injective
    (g := label P) fun y ↦ (rep_spec h y).2
  symm
  calc
    _ = ∑ k ∈ univ.image (rep P T), f (label P k) := by
      rw [sum_image hi.injOn]
      simp_rw [fun y ↦ (rep_spec h y).2]
    _ = _ := by
      rw [← sum_filter]
      congr 1
      ext k
      simp only [mem_image,mem_univ,true_and,mem_filter]
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨(rep_spec h y).1, by rw [(rep_spec h y).2]⟩
      · exact fun hk ↦ ⟨_,hk.2⟩

def readRow (x : Word m Cell) : Pattern m :=
  fun i ↦ if (x i).1 = 0 then none else some (x i).2

def readKey (x : Word m Cell) : Vec m :=
  fun i ↦ if (x i).1 = 0 then (x i).2 else 0

theorem readRow_first (s : Pattern m) (k : Vec m) :
    readRow (fun i ↦ first (s i) (k i)) = s := by
  funext i
  cases hs : s i <;> simp [readRow,hs,first]

theorem readKey_first (s : Pattern m) {k : Vec m} (hk : k ∈ cube (holes s)) :
    readKey (fun i ↦ first (s i) (k i)) = k := by
  funext i
  have hh := (inner_iff s k).mp hk i
  cases hs : s i with
  | none => simp [readKey,hs,first]
  | some a =>
    have he := hh.resolve_left (by simp [hs])
    simp [readKey,hs,first,he]

namespace Packing

variable {R : Type*} [Zero R] (L : Packing m r c)

def encode (A : Matrix (Edge L) (Middle r) R) (x y : Word m Cell) : R :=
  let s := readRow x
  let k := readKey x
  let p := fun i ↦ (y i).1
  let l := fun i ↦ (y i).2
  if hs : s ∈ L.rows then
    if rep L.inner (holes s) (label L.inner k) = k then
      A (⟨s,hs⟩, label L.outer l) (label L.inner k,label L.inner p)
    else 0
  else 0

def dataA (A : Matrix (Edge L) (Middle r) R) : Buffer R m :=
  fun x ↦ L.encode A (fun i ↦ (x i).1) (fun i ↦ (x i).2)

def dataB (B : Matrix (Middle r) (Edge L) R) : Buffer R m :=
  let M := Matrix.of fun e a ↦ B (a.2,a.1) e
  fun x ↦ L.encode M (fun i ↦ (x i).2) (fun i ↦ (x i).1)

def addr (e : Edge L) := rep L.outer (free e.1.val) e.2

theorem addr_spec (e : Edge L) :
    L.addr e ∈ cube (free e.1.val) ∧ label L.outer (L.addr e) = e.2 :=
  rep_spec (L.outside _ e.1.property) _

theorem at_A (A : Matrix (Edge L) (Middle r) R) (e : Edge L)
    {z : Vec m} (hz : label L.outer z = e.2) {k : Vec m} (hk : k ∈ cube (holes e.1.val)) (p : Vec m) :
    L.dataA A (keyA e.1.val k p z) =
      if rep L.inner (holes e.1.val) (label L.inner k) = k then
      A e (label L.inner k,label L.inner p) else 0 := by
  simp only [dataA, keyA, encode, readRow_first, readKey_first _ hk, dite_eq_left e.1.property,
    hz]

theorem at_B (B : Matrix (Middle r) (Edge L) R) (e : Edge L)
    {z : Vec m} (hz : label L.outer z = e.2) {p : Vec m} (hp : p ∈ cube (holes e.1.val)) (k : Vec m) :
    L.dataB B (keyB e.1.val k p z) =
      if rep L.inner (holes e.1.val) (label L.inner p) = p then
      B (label L.inner k,label L.inner p) e else 0 := by
  simp only [dataB, keyB, encode, readRow_first, readKey_first _ hp, dite_eq_left e.1.property,
    hz, Matrix.of_apply]

end Packing
end SparseCounting.Short
