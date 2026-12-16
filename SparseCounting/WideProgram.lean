import SparseCounting.WideRing
import SparseCounting.WideWindowPhysical
import SparseCounting.WideWindowSize

/-!
# One finite program before the ring and the inputs are chosen

A gate may read an input, 0, 1, -1, or an earlier gate. Gate zero
is the most recently computed value. All output selectors refer to
one common program. Its length is the number of binary gates.
-/

namespace SparseCounting.Wide

inductive Wire (I : Type) (n : ℕ) where
  | input (i : I)
  | zero
  | one
  | negOne
  | gate (i : Fin n)

inductive Program (I : Type) : ℕ → Type where
  | start : Program I 0
  | add {n : ℕ} (p : Program I n) (i j : Wire I n) : Program I (n+1)
  | mul {n : ℕ} (p : Program I n) (i j : Wire I n) : Program I (n+1)

namespace Program
variable {I : Type} {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def read (x : I → R) (v : Fin n → R) : Wire I n → R
  | .input i => x i
  | .zero => 0
  | .one => 1
  | .negOne => -1
  | .gate i => v i

def run (x : I → R) : {n : ℕ} → Program I n → Fin n → R
  | _, .start => Fin.elim0
  | _, .add p i j =>
    let v := run x p
    Fin.cons (read x v i + read x v j) v
  | _, .mul p i j =>
    let v := run x p
    Fin.cons (read x v i * read x v j) v

def eval (p : Program I n) (x : I → R) (a : Wire I n) := read x (run x p) a

def shift : Wire I n → Wire I (n+1)
  | .input i => .input i
  | .zero => .zero
  | .one => .one
  | .negOne => .negOne
  | .gate i => .gate i.succ

theorem read_cons (x : I → R) (v : Fin n → R) (z : R) (a : Wire I n) :
    read x (Fin.cons z v) (shift a) = read x v a := by
  cases a <;> rfl

theorem map_read (f : R →+* S) {x : I → R} {y : I → S} (hx : ∀ i, f (x i) = y i)
    {u : Fin n → R} {v : Fin n → S} (hv : ∀ i, f (u i) = v i) (a : Wire I n) :
    f (read x u a) = read y v a := by
  cases a <;> simp only [read,map_zero,map_one,map_neg,hx,hv]

theorem map_run (p : Program I n) (f : R →+* S) {x : I → R} {y : I → S}
    (hx : ∀ i, f (x i) = y i) (j : Fin n) : f (p.run x j) = p.run y j := by
  induction p with
  | start => exact Fin.elim0 j
  | add p a b ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [run,Fin.cons_zero,map_add,map_read f hx ih]
    | succ i => exact ih i
  | mul p a b ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [run,Fin.cons_zero,map_mul,map_read f hx ih]
    | succ i => exact ih i

theorem map_eval (p : Program I n) (f : R →+* S) {x : I → R} {y : I → S}
    (hx : ∀ i, f (x i) = y i) (a : Wire I n) : f (p.eval x a) = p.eval y a :=
  map_read f hx (p.map_run f hx) a

theorem extract (x : I → R) {T : Set R} (ht : Trace (Set.range x) n T) :
    ∃ p : Program I n, ∀ r, Ready T r → ∃ a : Wire I n, p.eval x a = r := by
  induction ht with
  | start =>
    refine ⟨.start,?_⟩
    rintro _ (⟨i,rfl⟩|rfl|rfl|rfl)
    · exact ⟨.input i,rfl⟩
    · exact ⟨.zero,rfl⟩
    · exact ⟨.one,rfl⟩
    · exact ⟨.negOne,rfl⟩
  | add _ ha hb ih =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨a,rfl⟩ := h _ ha
    obtain ⟨b,rfl⟩ := h _ hb
    refine ⟨.add p a b,fun r hr ↦ ?_⟩
    rcases hr with (rfl|hr)|hr
    · exact ⟨.gate 0,rfl⟩
    · obtain ⟨i,rfl⟩ := h _ (.inl hr)
      exact ⟨shift i,read_cons x _ _ i⟩
    · obtain ⟨i,rfl⟩ := h _ (.inr hr)
      exact ⟨shift i,read_cons x _ _ i⟩
  | mul _ ha hb ih =>
    obtain ⟨p,h⟩ := ih
    obtain ⟨a,rfl⟩ := h _ ha
    obtain ⟨b,rfl⟩ := h _ hb
    refine ⟨.mul p a b,fun r hr ↦ ?_⟩
    rcases hr with (rfl|hr)|hr
    · exact ⟨.gate 0,rfl⟩
    · obtain ⟨i,rfl⟩ := h _ (.inl hr)
      exact ⟨shift i,read_cons x _ _ i⟩
    · obtain ⟨i,rfl⟩ := h _ (.inr hr)
      exact ⟨shift i,read_cons x _ _ i⟩

end Program
end SparseCounting.Wide
