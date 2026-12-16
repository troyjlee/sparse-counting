import SparseCounting.WideRecursion
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# A single division-free integer circuit for each shape

A trace in the free commutative ring on all matrix entries specifies
one program. Evaluating every gate by a ring homomorphism specializes
the same program simultaneously to all inputs in any commutative ring.
-/

noncomputable section
namespace SparseCounting.Wide

abbrev Var (n m : ℕ) := (Fin n × Fin m) ⊕ (Fin m × Fin n)
abbrev Free (n m : ℕ) := MvPolynomial (Var n m) ℤ

def inputs (n m : ℕ) : Set (Free n m) := Set.range MvPolynomial.X
def fst (n m : ℕ) : Left (Free n m) n m :=
  Matrix.of fun i j ↦ MvPolynomial.X (.inl (i,j))
def snd (n m : ℕ) : Right (Free n m) n m :=
  Matrix.of fun i j ↦ MvPolynomial.X (.inr (i,j))

def out (n m : ℕ) (p : Fin n × Fin n) : Free n m := (fst n m * snd n m) p.1 p.2

def Universal (n m c : ℕ) :=
  Builds (inputs n m) (Set.range (out n m)) c

variable {n m c d : ℕ} {B : Type*} [CommRing B]

theorem Universal.weaken (h : Universal n m c) (hc : c ≤ d) :
    Universal n m d := Builds.weaken h hc

theorem Universal.base (hn : 0 < n) (hm : m^250 ≤ n^43) :
    Universal n m (baseGates n*n^2) := by
  apply Base.short (S := inputs n m) hn (by simpa using hm : (Fintype.card (Fin m))^250 ≤ n^43)
    (fst n m) (snd n m)
  · exact fun i j ↦ .inl ⟨.inl (i,j),rfl⟩
  · exact fun i j ↦ .inl ⟨.inr (i,j),rfl⟩

/-- Useful also for feeding the circuit into a second algorithm. -/
theorem Universal.specialize (h : Universal n m c) {S : Set B} (x : Left B n m)
    (y : Right B n m) (hx : ∀ i j, Ready S (x i j)) (hy : ∀ i j, Ready S (y i j)) :
    Builds S (Base.entries (x*y)) c := by
  let f : Var n m → B := Sum.elim (fun p ↦ x p.1 p.2) (fun p ↦ y p.1 p.2)
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom B) f
  have hφ (i : Var n m) : φ (MvPolynomial.X i) = f i := MvPolynomial.eval₂Hom_X' _ _ _
  refine ((Builds.map h φ).input ?_).read ?_
  · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    rw [hφ]
    cases i with
    | inl p => exact hx _ _
    | inr p => exact hy _ _
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    refine .inl ⟨_,⟨(i,j),rfl⟩,?_⟩
    simp only [out,fst,snd,Matrix.mul_apply,map_sum,map_mul,Matrix.of_apply,hφ,
      f,Sum.elim_inl,Sum.elim_inr]

open Short.Circuit (Inputs entries in_entries)

theorem Universal.all_inputs (h : Universal n m c) (R : Type*) [CommRing R] :
    Builds (entries (fun x : Inputs R n (Fin m) ↦ x.1) ∪
      entries (fun x : Inputs R n (Fin m) ↦ x.2))
      (entries (fun x : Inputs R n (Fin m) ↦ x.1*x.2)) c := by
  let A : Left (Inputs R n (Fin m) → R) n m :=
    Matrix.of fun i j x ↦ x.1 i j
  let D : Right (Inputs R n (Fin m) → R) n m :=
    Matrix.of fun i j x ↦ x.2 i j
  refine (h.specialize A D ?_ ?_).read ?_
  · exact fun i j ↦ .inl (.inl (in_entries _ i j))
  · exact fun i j ↦ .inl (.inr (in_entries _ i j))
  rintro _ ⟨⟨i,j⟩,rfl⟩
  refine .inl ⟨(i,j),?_⟩
  funext x
  simp only [Matrix.mul_apply,A,D,Matrix.of_apply,Finset.sum_apply,Pi.mul_apply]

open Cyclo (Ext source embed)

/-- Two scaled programs over different cyclotomic quotients suffice. -/
theorem Universal.from_two {k j e f c₂ c₃ : ℕ}
    (h₂ : Scaled (inputs n m) (out n m) (2^(k+1)) e c₂)
    (h₃ : Scaled (inputs n m) (out n m) (3^(j+1)) f c₃) :
    Universal n m (gateBound (n^2) c₂ c₃ k e j f) := by
  simpa only [Universal,Fintype.card_prod,Fintype.card_fin,sq] using two_runs h₂ h₃

variable {H a b u v ρ P q e k : ℕ}

/-- Apply the recursion, use all H² copies and restrict to the requested
outside and inside dimensions. -/
theorem scaled_run (hl : Layer (source q (inputs n m)) (H*H) a b u v ρ P
      ((q : Ext (Free n m) q)^e))
    (hu : u^2 ≤ ρ) (ha : 0 < a) (hb : b^8 ≤ a)
    (hn : n ≤ H*(a*u^k)) (hm : m ≤ b*v^k) :
    Scaled (inputs n m) (out n m) q (e*k)
      (H*H*ρ^k*a^2*(baseGates a+2*k*P)) := by
  let φ := embed (Free n m) q
  let x : Left (Ext (Free n m) q) n m := Matrix.of fun i j ↦ φ (fst n m i j)
  let y : Right (Ext (Free n m) q) n m := Matrix.of fun i j ↦ φ (snd n m i j)
  have h := (hl.run hu ha hb k).pad Set.Subset.rfl hn hm x y
    (fun i j ↦ .inl (.inl ⟨_,⟨.inl (i,j),rfl⟩,rfl⟩))
    (fun i j ↦ .inl (.inl ⟨_,⟨.inr (i,j),rfl⟩,rfl⟩))
  simpa only [Scaled,cells,out,pow_mul,x,y,φ,Matrix.mul_apply,Matrix.of_apply,map_sum,map_mul]
    using h

end SparseCounting.Wide
