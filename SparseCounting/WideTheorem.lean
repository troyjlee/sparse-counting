import SparseCounting.WideProgram

/-!
# One program for every commutative coefficient ring

The program and the output wire for each entry are chosen before
quantifying over the commutative ring and the two input matrices.
-/

namespace SparseCounting.Wide

def arguments {n m : ℕ} {R : Type*} (A : Left R n m) (B : Right R n m) : Var n m → R :=
  Sum.elim (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)

theorem Universal.program {n m c : ℕ} (h : Universal n m c) :
    ∃ k ≤ c, ∃ (p : Program (Var n m) k) (w : Fin n → Fin n → Wire (Var n m) k),
      ∀ (R : Type*) [CommRing R] (A : Left R n m) (B : Right R n m) (i j : Fin n),
        p.eval (arguments A B) (w i j) = (A*B) i j := by
  obtain ⟨k,hk,T,ht,ho⟩ := h
  obtain ⟨p,hp⟩ := Program.extract (MvPolynomial.X : Var n m → Free n m) ht
  have he (i j : Fin n) : ∃ a, p.eval MvPolynomial.X a = out n m (i,j) :=
    hp _ (ho _ ⟨(i,j),rfl⟩)
  choose w hw using he
  refine ⟨k,hk,p,w,?_⟩
  intro R inst A B i j
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) (arguments A B)
  have hφ (v : Var n m) : φ (MvPolynomial.X v) = arguments A B v :=
    MvPolynomial.eval₂Hom_X' _ _ _
  rw [← p.map_eval φ hφ,hw]
  simp only [out,fst,snd,Matrix.mul_apply,Matrix.of_apply,map_sum,map_mul,hφ,
    arguments,Sum.elim_inl,Sum.elim_inr]

end SparseCounting.Wide

namespace SparseCounting
open Wide

/-- A single finite program of binary additions and multiplications,
with the only literal constants 0, 1, -1. Each wire may read any input
or any earlier gate. The size bound holds for the entire output matrix. -/
theorem rectangular_ring_program {α : ℝ} (ha : α < 1/2) :
    ∃ C d : ℕ, ∀ n m : ℕ, 0 < n → (m : ℝ) ≤ (n : ℝ)^α →
      ∃ k ≤ n^2*(C*(Nat.clog 2 n+1)^d),
        ∃ (p : Program (Var n m) k) (w : Fin n → Fin n → Wire (Var n m) k),
          ∀ (R : Type*) [CommRing R] (A : Matrix (Fin n) (Fin m) R)
            (B : Matrix (Fin m) (Fin n) R) (i j : Fin n),
            p.eval (arguments A B) (w i j) = (A*B) i j := by
  obtain ⟨C,d,h⟩ := Wide.fast ha
  exact ⟨C,d,fun n m hn hm ↦ (h n m hn hm).program⟩

end SparseCounting
