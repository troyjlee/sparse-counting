import SparseCounting.Rank
import Mathlib.Data.Fintype.Sum

/-!
# Multilinear representations on the Boolean cube

An expansion is a finite family of scalar multiples of squarefree monomials.
Allowing repeated supports gives an upper bound even before collecting terms.
The bit variables and terms are the same ones used by `Table`.
-/

open Finset

namespace SparseCounting

variable {n : ℕ} {K : Type*} [Field K]

def monomial (K : Type*) [Field K] (s : Finset (Fin n)) (z : Bits n) : K :=
  ∏ i ∈ s, bit K (z i)

/-- Degree at most d and at most s terms in the same expansion. -/
def Sparse (f : Bits n → K) (d s : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → K) (v : I → Finset (Fin n)),
    Fintype.card I ≤ s ∧ (∀ i, (v i).card ≤ d) ∧
    ∀ z, f z = ∑ i, c i * monomial K (v i) z

namespace Sparse

variable {f g : Bits n → K} {d e s t : ℕ}

theorem mono (hf : Sparse f d s) (hd : d ≤ e) (hs : s ≤ t) : Sparse f e t := by
  obtain ⟨I, inst, c, v, hc, hv, he⟩ := hf
  exact ⟨I, inst, c, v, hc.trans hs, fun i ↦ (hv i).trans hd, he⟩

theorem congr (hf : Sparse f d s) (h : ∀ z, f z = g z) : Sparse g d s :=
  funext h ▸ hf

theorem zero (d : ℕ) : Sparse (fun _ : Bits n ↦ (0 : K)) d 0 := by
  refine ⟨Empty, inferInstance, 0, fun _ ↦ ∅, by simp, by simp, ?_⟩
  simp

theorem const (a : K) : Sparse (fun _ : Bits n ↦ a) 0 1 := by
  refine ⟨Unit, inferInstance, fun _ ↦ a, fun _ ↦ ∅, by simp, by simp, ?_⟩
  simp [monomial]

theorem coord (i : Fin n) : Sparse (fun z : Bits n ↦ bit K (z i)) 1 1 := by
  refine ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ {i}, by simp, by simp, ?_⟩
  simp [monomial]

theorem add (hf : Sparse f d s) (hg : Sparse g d t) :
    Sparse (fun z ↦ f z + g z) d (s + t) := by
  obtain ⟨I, iI, c, v, hc, hv, hf⟩ := hf
  obtain ⟨J, iJ, b, u, hb, hu, hg⟩ := hg
  refine ⟨I ⊕ J, inferInstance, Sum.elim c b, Sum.elim v u, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hc hb
  · rintro (i | j)
    · exact hv i
    · exact hu j
  · intro z
    simp only [Fintype.sum_sum_type, hf, hg, Sum.elim_inl, Sum.elim_inr]

/-- On bits a repeated variable can be kept just once. -/
theorem monomial_union (a b : Finset (Fin n)) (z : Bits n) :
    monomial K (a ∪ b) z = monomial K a z * monomial K b z := by
  unfold monomial
  rw [← Finset.prod_union_inter]
  by_cases h : ∃ i ∈ a ∩ b, bit K (z i) = 0
  · obtain ⟨i, hi, hz⟩ := h
    rw [Finset.prod_eq_zero (mem_union.mpr (Or.inl (mem_inter.mp hi).1)) hz, zero_mul]
  · have h1 : ∏ i ∈ a ∩ b, bit K (z i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hn : bit K (z i) ≠ 0 := fun e ↦ h ⟨i, hi, e⟩
      cases he : z i <;> simp [bit, he] at hn ⊢
    rw [h1, mul_one]

theorem mul (hf : Sparse f d s) (hg : Sparse g e t) :
    Sparse (fun z ↦ f z * g z) (d + e) (s * t) := by
  obtain ⟨I, iI, c, v, hc, hv, hf⟩ := hf
  obtain ⟨J, iJ, b, u, hb, hu, hg⟩ := hg
  refine ⟨I × J, inferInstance, fun a ↦ c a.1 * b a.2,
    fun a ↦ v a.1 ∪ u a.2, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul hc hb
  · exact fun a ↦ (card_union_le _ _).trans (Nat.add_le_add (hv a.1) (hu a.2))
  · intro z
    simp only [hf, hg, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [monomial_union, mul_mul_mul_comm]

variable {ι : Type*}

theorem sum (S : Finset ι) (F : ι → Bits n → K) (h : ∀ i ∈ S, Sparse (F i) d s) :
    Sparse (fun z ↦ ∑ i ∈ S, F i z) d (S.card * s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (n := n) (K := K) d)
  | @insert i S hi ih =>
    simp only [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm (S.card * s)]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem prod (S : Finset ι) (F : ι → Bits n → K) (D B : ι → ℕ)
    (h : ∀ i ∈ S, Sparse (F i) (D i) (B i)) :
    Sparse (fun z ↦ ∏ i ∈ S, F i z) (∑ i ∈ S, D i) (∏ i ∈ S, B i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (const (n := n) (1 : K))
  | @insert i S hi ih =>
    simp only [sum_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

end Sparse
end SparseCounting
