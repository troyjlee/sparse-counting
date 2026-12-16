import SparseCounting.ExpansionStep

/-!
# Expected expansion time for the joint counting theorem

The deterministic part counts sparse term and index operations. A
dictionary update can use linear search. The random part charges for
fair bits, rejecting trials, and converting tuples to permutations.
The theorem is for the specified recursive program at integral precision
rounded up from the requested accuracy.
-/

noncomputable section
open Finset
namespace SparseCounting.Expansion

variable {p n A T : ℕ} [hp : Fact p.Prime]

def Program.expectedWork (B : Program p n) : ℝ :=
  B.coins.expected + ∑ i, B.coins.probability i * (B.run i).2

def Program.error (B : Program p n) (z : Bits n) : ℝ :=
  ∑ i, B.coins.probability i * flag (¬ (B.run i).1.Correct z)

omit hp in
theorem Program.law (B : Program p n) (f : B.Ω → ℝ) :
    ∑ i, B.coins.probability i * f i = avg f := by
  simp_rw [Source.uniform B.coins]
  rw [← mul_sum, avg, div_eq_inv_mul]

omit hp in
theorem Program.total (B : Program p n) : ∑ i, B.coins.probability i = 1 := by
  simpa only [mul_one, avg_const] using B.law (fun _ ↦ 1)

theorem Good.cost {B : Program p n} (h : Good B T A) :
    B.expectedWork ≤ (↑(width T (degree p T n A)^32) : ℝ) := by
  let W := width T (degree p T n A)^32
  have hi (i : B.Ω) : ((B.run i).2 : ℝ) ≤ (W : ℝ) - B.coins.charge := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast (h.1 i).2.2
  have hm : avg (fun i ↦ ((B.run i).2 : ℝ)) ≤ (W : ℝ) - B.coins.charge := by
    apply le_trans _ (avg_const (Ω := B.Ω) _).le
    exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ ↦ hi i)) (by positivity)
  rw [Program.expectedWork, B.law (fun i ↦ ((B.run i).2 : ℝ))]
  exact (add_le_add B.coins.expected_le hm).trans_eq (by unfold W; ring)

theorem Good.error {B : Program p n} (h : Good B T A) (z : Bits n) :
    (2 : ℝ)^A * B.error z ≤ 1 := by
  rw [Program.error, B.law (fun i ↦ flag (¬ (B.run i).1.Correct z))]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, chance] using (chance_spec _ _).mpr (h.2 z)

/-- Number of bits in the common size and work ceiling. -/
def exponent (p T n A : ℕ) := (Nat.log 2 T + 4101) * degree p T n A * 32

theorem integral (hT : 128 ≤ T) (hn : 0 < n) (ha : 1 ≤ A) :
    let B := build p hT n A
    let d := exponent p T n A
    (∀ i, (B.run i).1.size ≤ 2^d ∧ (B.run i).1.DegreeLE d ∧ (B.run i).2 ≤ 2^d) ∧
    B.expectedWork ≤ (2 : ℝ)^d ∧
    ∀ z, (2 : ℝ)^A * B.error z ≤ 1 := by
  intro B d
  have h := build_good (p := p) hT hn ha
  have he : width T (degree p T n A)^32 = 2^d := (pow_mul _ _ _).symm
  refine ⟨?_, h.cost.trans_eq (by rw [he]; push_cast; rfl), h.error⟩
  intro i
  obtain ⟨hs,hd,hc⟩ := h.1 i
  refine ⟨hs.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_right _ (by decide : 0 < 32))), ?_, ?_⟩
  · exact fun a ↦ (hd a).trans ((Nat.le_mul_of_pos_left _
      (by omega : 0 < Nat.log 2 T + 4101)).trans (Nat.le_mul_of_pos_right _ (by decide)))
  · exact (Nat.le_add_left _ _).trans (hc.trans_eq he)

/-- A fixed polynomial overhead per term operation preserves the same
exponential order. This covers, for example, scanning the n-bit masks
for a dictionary comparison or a union. -/
theorem polynomial_overhead (hT : 128 ≤ T) (hn : 0 < n) (ha : 1 ≤ A) (c : ℕ) :
    let B := build p hT n A
    let d := exponent p T n A
    (n+1 : ℝ)^c * B.expectedWork ≤ (2:ℝ)^(d*(c+1)) := by
  intro B d
  have hn' : n+1 ≤ 2^d := (width_space (p := p) hT hn ha).2.1.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by decide : 0 < 32)))
  have he : (n : ℝ) + 1 ≤ 2^d := by exact_mod_cast hn'
  have hw : B.expectedWork ≤ (2:ℝ)^d := (integral (p := p) hT hn ha).2.1
  rw [pow_mul, pow_succ]
  exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he c) (by positivity))

end SparseCounting.Expansion

namespace SparseCounting
open Expansion

/-- Counting with an explicit sampling program. Every draw has bounded
degree, total size and deterministic expansion work. The expected work
also includes all the fair-bit trials used to draw that outcome. -/
theorem counting_expansion_time (p : ℕ) [Fact p.Prime] :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a : ℝ), 0 < n → 1 ≤ a →
      let B := Expansion.build p (by decide : 128 ≤ 4096) n ⌈a⌉₊
      ∃ d : ℕ, (d : ℝ) ≤ C * Real.sqrt (n*a) ∧
        (∀ i, (B.run i).1.size ≤ 2^d ∧ (B.run i).1.DegreeLE d ∧ (B.run i).2 ≤ 2^d) ∧
        B.expectedWork ≤ (2 : ℝ)^d ∧ ∀ z, B.error z ≤ (2 : ℝ)^(-a) := by
  let T : ℕ := 4096
  let c := (Nat.log 2 T + 4101) * (T + 2 * localDegree p) * 32
  have hc : 0 < c := by unfold c T; positivity
  refine ⟨(c : ℝ) * 2, by positivity, ?_⟩
  intro n a hn ha B
  have hA : 1 ≤ ⌈a⌉₊ := by exact_mod_cast ha.trans (Nat.le_ceil _)
  obtain ⟨hs,hw,he⟩ := Expansion.integral (p := p) (by decide : 128 ≤ T) hn hA
  refine ⟨exponent p T n ⌈a⌉₊, ?_, hs, hw, ?_⟩
  · have eq : exponent p T n ⌈a⌉₊ = c * Nat.sqrt (n * ⌈a⌉₊) := by
      unfold c exponent degree
      ring
    rw [eq, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sqrt_round_up n ha) (Nat.cast_nonneg c)
  · intro z
    have herr : B.error z ≤ 1 / (2 : ℝ)^⌈a⌉₊ :=
      (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact he z)
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← one_div]
    refine herr.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)

end SparseCounting
