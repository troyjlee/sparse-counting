import SparseCounting.LemmaFive
import SparseCounting.Radii

/-!
# The joint pointwise counting bound

Specialize Lemma 5 to the sample length and radii of the recurrence.
The resulting predictor no longer requires a coverage hypothesis.
-/

noncomputable section
namespace SparseCounting

variable {p T n A : ℕ} [hp : Fact p.Prime]

theorem coverage (hT : 128 ≤ T) (hn : T < n) (ha : 1 ≤ A) : Covers p T n A := by
  let k := Nat.clog 2 n
  let L := Layout.dyadic p T k
  have hpad : n ≤ 2^k := Nat.le_pow_clog (by decide) _
  have hu : 2^k ≤ 2*n := (root_padding (by omega : 1 < n)).le
  have ht : T < 2^k := hn.trans_le hpad
  have hk : 4 ≤ k := by
    by_contra! h
    have he : 2^k ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let _ : NeZero n := ⟨by omega⟩
  let _ : NeZero (n / 64) := ⟨by omega⟩
  refine ⟨Equiv.Perm (Fin n) × (Fin (n / 64) → Fin n), inferInstance, inferInstance,
    Prod.fst, Prod.snd, L.sampleCenter hpad, ?_⟩
  intro z
  apply (chance_spec _ _).mp
  have h := Layout.lemma_five (p := p) (m := n / 64) hpad hu hk ht z
    (by exact_mod_cast ha : (1 : ℝ) ≤ A) (by norm_num : (16 : ℝ) ≤ 100)
  rw [Real.rpow_natCast] at h
  push_cast
  exact h

/-- One draw predicts all Hamming weight indicators. The error bound
is pointwise in the input and the size bound is across all outputs. -/
theorem counting (hT : 128 ≤ T) (n A : ℕ) (ha : 1 ≤ A) :
    Predicts p T n (2 ^ A) ((T + 2 * (4 * p * radiusConstant p)) * Nat.sqrt (n * A)) :=
  count_of_coverage hT (fun _ _ hn hA _ ↦ coverage hT hn hA) n A ha

omit hp in
theorem sqrt_round_up (n : ℕ) {a : ℝ} (ha : 1 ≤ a) :
    (Nat.sqrt (n * ⌈a⌉₊) : ℝ) ≤ 2 * Real.sqrt (n * a) := by
  have ha' : 0 ≤ a := by linarith
  have h : (⌈a⌉₊ : ℝ) ≤ 4 * a := by linarith [Nat.ceil_lt_add_one ha']
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), sq]
  calc
    _ ≤ (n : ℝ) * ⌈a⌉₊ := by exact_mod_cast Nat.sqrt_le (n * ⌈a⌉₊)
    _ ≤ n * (4 * a) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The degree and sparsity conclusions of the counting theorem for real
accuracy. One constant works for every input length and accuracy. -/
theorem counting_real (p : ℕ) [Fact p.Prime] :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a : ℝ), 1 ≤ a →
      ∃ (d : ℕ) (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Table n (ZMod p)),
        (d : ℝ) ≤ C * Real.sqrt (n * a) ∧
        (∀ i, (P i).size ≤ 2^d) ∧ (∀ i, (P i).DegreeLE d) ∧
        ∀ z, chance (fun i ↦ ¬ (P i).Correct z) ≤ (2 : ℝ)^(-a) := by
  let T : ℕ := 4096
  let K := T + 2 * (4 * p * radiusConstant p)
  let B := Nat.log 2 T + 4101
  have hT : 128 ≤ T := by decide
  have hk : 0 < K := by unfold K; omega
  have hb : 0 < B := by unfold B; omega
  refine ⟨(↑B : ℝ) * K * 2, by positivity, ?_⟩
  intro n a ha
  have ha' : 1 ≤ ⌈a⌉₊ := by exact_mod_cast ha.trans (Nat.le_ceil _)
  obtain ⟨Ω, fi, ne, P, hs, hd, he⟩ := counting (p := p) hT n _ ha'
  let D := K * Nat.sqrt (n * ⌈a⌉₊)
  refine ⟨B * D, Ω, fi, ne, P, ?_, hs, ?_, ?_⟩
  · unfold D
    push_cast
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sqrt_round_up n ha) (Nat.cast_nonneg K)) (Nat.cast_nonneg B)).trans_eq (by ring)
  · exact fun i j ↦ (hd i j).trans (Nat.le_mul_of_pos_left D hb)
  · intro z
    have herr := (chance_spec _ _).mpr (he z)
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← one_div, le_div_iff₀ (by positivity),
      mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (chance_nonneg _)) herr
    push_cast
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)

end SparseCounting
