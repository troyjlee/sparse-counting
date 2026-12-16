import SparseCounting.Alphabet
import SparseCounting.CharacterShift

/-!
# Tensor powers of a fixed character table

The Fourier hypothesis below is weakened to the range b ≤ n. For a
nontrivial base group the logarithm of the group size is at least one.
-/

noncomputable section
open Matrix Finset
namespace SparseCounting
variable {α β K : Type} [Fintype α] [Fintype β] [Field K] {T : Matrix α β K}

def TensorRigidity (T : Matrix α β K) : Prop :=
  ∀ (n : ℕ) (b : ℝ) (R : ℕ), 16 ≤ b → b ≤ n →
    UniformRankLE (tensorTable T n) ((2 : ℝ)^(-b)) R →
    Real.sqrt (n*b) ≤ 7 * Real.logb 2 R

omit [Fintype α] [Fintype β] in
theorem tensor_alphabet {ζ : K} {m : ℕ} (hm : 0 < m) (hz : ζ^m = 1)
    (he : ∀ x y, ∃ j : ℕ, T x y = ζ^j) :
    ∃ S : Finset K, ∀ (n : ℕ) x y, tensorTable T n x y ∈ S := by
  classical
  choose j hj using he
  refine ⟨(range m).image (fun i ↦ ζ^i),?_⟩
  intro n x y
  let a := ∑ i, j (x i) (y i)
  refine mem_image.mpr ⟨a % m,mem_range.mpr (Nat.mod_lt _ hm),?_⟩
  rw [tensorTable,of_apply,prod_congr (s₂ := univ) rfl (fun i _ ↦ hj (x i) (y i)),
    prod_pow_eq_pow_sum]
  change ζ^(a%m) = ζ^a
  exact (show ζ^(a%m) = ζ^(a%m + m * (a/m)) by rw [pow_add,pow_mul,hz,one_pow,mul_one]).trans
    (by rw [Nat.mod_add_div])

variable [AddCommGroup α] [AddCommGroup β]

theorem tensor_lower (ht : IsBicharacter T) (hr : TensorRigidity T)
    {S : Finset K} (hs : ∀ (n : ℕ) x y, tensorTable T n x y ∈ S) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ (n : ℕ) (a : ℝ) (R : ℕ), N ≤ n →
      Real.logb 2 3 ≤ a → a ≤ n → UniformRankLE (tensorTable T n) ((2 : ℝ)^(-a)) R →
      Real.sqrt (n*a) ≤ C * Real.logb 2 R := by
  obtain ⟨L,hL⟩ := alphabet_amplification S (show (0 : ℝ) < 2^(-(16 : ℝ)) by positivity)
  let C := 7*((L : ℝ)+1)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨max 16 ⌈(4*C)^2⌉₊,2*C,by positivity,?_⟩
  intro n a R hn ha hu hp
  obtain ⟨hn,hc⟩ := max_le_iff.mp hn
  obtain ⟨d,hd,hl⟩ := rank_round R
  have hc' : 4*C ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
  have hh : Real.sqrt (n*a) ≤ C*((d : ℝ)+1) := by
    have hw := ((ht.tensor n).uniform_iff _ _).mp hp
    by_cases hb : 16 ≤ a
    · have h := hr n a _ hb hu (hw.mono le_rfl hd).uniform
      rw [Nat.cast_pow,Nat.cast_ofNat,log_two_pow] at h
      unfold C
      nlinarith [show (0 : ℝ) ≤ L*(d : ℝ) by positivity]
    · have h' := hL (hs n) (hw.mono ((error_third ha).trans (by norm_num)) hd)
      have h := hr n 16 _ le_rfl (by exact_mod_cast hn) h'.uniform
      rw [Nat.cast_pow,Nat.cast_ofNat,log_two_pow] at h
      push_cast at h
      refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_of_not_ge hb)
        (Nat.cast_nonneg n))).trans (h.trans ?_)
      unfold C
      linarith
  linarith [hc'.trans (height_bounds ha hu).1,mul_le_mul_of_nonneg_left hl hC.le]

theorem character_bounds (p : ℕ) [Fact p.Prime] [CharP K p] (ht : IsBicharacter T)
    {ζ : K} {m : ℕ} (hm : 0 < m) (hz : ζ^m = 1)
    (he : ∀ x y, ∃ j : ℕ, T x y = ζ^j) (hr : TensorRigidity T) :
    ∃ (N : ℕ) (C D : ℝ), 0 < C ∧ 0 < D ∧ ∀ (n : ℕ) (a : ℝ), N ≤ n →
      Real.logb 2 3 ≤ a → a ≤ n →
      (∃ d : ℕ, (d : ℝ) ≤ C * Real.sqrt (n*a) ∧
        MeasureRankLE (tensorTable T n) ((2 : ℝ)^(-a)) (2^d)) ∧
      (∀ R : ℕ, MeasureRankLE (tensorTable T n) ((2 : ℝ)^(-a)) R →
        Real.sqrt (n*a) ≤ D * Real.logb 2 R) := by
  obtain ⟨S,hs⟩ := tensor_alphabet hm hz he
  obtain ⟨N,D,hD,hl⟩ := tensor_lower ht hr hs
  obtain ⟨C,hC,hu⟩ := tensor_upper p T ζ he
  refine ⟨N,C,D,hC,hD,?_⟩
  intro n a hn ha han
  obtain ⟨d,hd,hp⟩ := hu n a (log_three_bounds.1.trans ha)
  exact ⟨⟨d,hd,hp.to_measure⟩,fun R h ↦ hl n a R hn ha han (h.uniform (by positivity))⟩

end SparseCounting
