import SparseCounting.ExponentCode
import SparseCounting.RankBounds

/-!
# Rank upper bounds for tensor powers

A fixed table whose entries are powers of a common field element
includes a character table presented using a primitive root.
-/

noncomputable section
open Matrix Finset
namespace SparseCounting
variable {α β K : Type} [Fintype α] [Fintype β] [Field K]

def tensorTable (T : Matrix α β K) (n : ℕ) : Matrix (Fin n → α) (Fin n → β) K :=
  Matrix.of fun x y ↦ ∏ i, T (x i) (y i)

theorem tensor_upper (p : ℕ) [Fact p.Prime] [CharP K p] (T : Matrix α β K) (ζ : K)
    (hT : ∀ x y, ∃ j : ℕ, T x y = ζ^j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a : ℝ), 1 ≤ a →
      ∃ d : ℕ, (d : ℝ) ≤ C * Real.sqrt (n*a) ∧
        PRankLE (tensorTable T n) ((2 : ℝ)^(-a)) (2^d) := by
  classical
  choose j hj using hT
  let m := univ.sup (fun t : α × β ↦ j t.1 t.2)
  have hm (x y) : j x y ≤ m := le_sup (f := fun t : α × β ↦ j t.1 t.2) (mem_univ (x,y))
  let k := Fintype.card β * m
  obtain ⟨C,hC,h⟩ := intersection_upper p K
  refine ⟨C * (Real.sqrt k + 1),by positivity,?_⟩
  intro n a ha
  obtain ⟨u,v,he⟩ := exponent_code j hm n
  obtain ⟨d,hd,hp⟩ := h (n*k) a ha
  refine ⟨d,hd.trans ?_,?_⟩
  · rw [Nat.cast_mul,show (n : ℝ)*k*a = k*(n*a) by ring,
      Real.sqrt_mul (by positivity), ← mul_assoc]
    gcongr
    linarith
  · have hu := (hp (fun w ↦ ζ^w.val)).submatrix u v
    have ht : (Matrix.of (fun x y : Bits (n*k) ↦ ζ^(weight (intersection x y)).val)).submatrix
        u v = tensorTable T n := by
      ext x y
      change ζ^(overlap (u x) (v y)) = ∏ i, T (x i) (y i)
      rw [he,Finset.prod_congr (s₂ := univ) rfl (fun i _ ↦ hj (x i) (y i)),Finset.prod_pow_eq_pow_sum]
    exact ht ▸ hu

end SparseCounting
