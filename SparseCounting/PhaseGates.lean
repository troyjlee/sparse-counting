import SparseCounting.EntryRank

/-!
# Two phases and a weighted swap

Matrices of gates have their inputs on rows and outputs on columns,
so multiplication lists the gates in execution order. A pair of
separate maps acts independently on the two registers.
-/

noncomputable section
open Matrix
open scoped Classical
namespace SparseCounting
namespace Fourier
variable {A B C D K : Type} [Field K]

abbrev Gate (A B C D K : Type) := Matrix (A × B) (C × D) K

def separate (U : Matrix A C K) (V : Matrix B D K) : Gate A B C D K :=
  Matrix.of fun i j ↦ U i.1 j.1 * V i.2 j.2

def phase (T : Matrix A B K) : Gate A B A B K := diagonal (fun u ↦ T u.1 u.2)

def swap (W : Matrix A B K) : Gate A B B A K :=
  Matrix.of fun i j ↦ if i.1 = j.2 ∧ i.2 = j.1 then W i.1 i.2 else 0

theorem phase_right [Fintype A] [Fintype B] (T : Matrix A B K)
    (M : Gate C D A B K) (i : C × D) (j : A × B) :
    (M * phase T) i j = M i j * T j.1 j.2 :=
  Matrix.mul_diagonal _ _ _ _

theorem phase_left [Fintype A] [Fintype B] (T : Matrix A B K)
    (M : Gate A B C D K) (i : A × B) (j : C × D) :
    (phase T * M) i j = T i.1 i.2 * M i j :=
  Matrix.diagonal_mul _ _ _ _

theorem phase_ne {T : Matrix A B K} (ht : T ≠ 0) : phase T ≠ 0 := by
  intro h
  apply ht
  ext a b
  have he := congrArg (fun M : Gate A B A B K ↦ M (a,b) (a,b)) h
  simpa [phase] using he

theorem swap_ne [Nonempty A] [Nonempty B] {W : Matrix A B K}
    (hw : ∀ a b, W a b ≠ 0) : swap W ≠ 0 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  intro h
  have he := congrArg (fun M : Gate A B B A K ↦ M (a,b) (b,a)) h
  exact hw a b (by simpa [swap] using he)

def TwoPhaseSwap [Fintype A] [Fintype B] (F : Matrix A B K) : Prop :=
  ∃ (D : Matrix B A K) (U : Matrix B A K) (V : Matrix A B K) (U' : Matrix A B K)
    (V' : Matrix B A K) (U'' : Matrix B A K) (V'' : Matrix A B K) (W : Matrix B A K),
    (∀ x y, W x y ≠ 0) ∧
    (separate U V * phase F * separate U' V') * (phase D * separate U'' V'') = swap W

end Fourier
end SparseCounting
