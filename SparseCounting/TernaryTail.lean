import SparseCounting.TernaryMoment
import SparseCounting.OverlapBand

/-!
# The ternary encoding lies in the central interval with high probability
-/

noncomputable section
open Finset
namespace SparseCounting
variable {r : ℕ} {b : ℝ}

theorem trit_side (x : Trits r) (hr : 0 < r) (hb : 16 ≤ b) {s : ℝ} (hs : s^2 = 1) :
    chance (fun y ↦ 4 * Real.sqrt (r*b) ≤ s * tritSum x y) ≤ Real.exp (-8*b) := by
  let H := Real.sqrt (r*b)
  let t := 4*H/r
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hH : H^2 = r*b := Real.sq_sqrt (by positivity)
  have ht : 0 ≤ t := by unfold t H; positivity
  have he : Real.exp (-8*b) * Real.exp (t*(4*H)) = Real.exp (r*((t*s)^2/2)) := by
    rw [← Real.exp_add,mul_pow,hs]
    congr 1
    unfold t
    field_simp
    nlinarith
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t*(4*H)))
  rw [he,chance,← avg_mul]
  refine le_trans (avg_mono ?_) (trit_sum_moment x (t*s))
  intro y
  by_cases hy : 4*H ≤ s * tritSum x y
  · rw [flag_true hy,one_mul,Real.exp_le_exp,mul_assoc]
    exact mul_le_mul_of_nonneg_left hy ht
  · rw [flag_false hy,zero_mul]
    exact (Real.exp_pos _).le

theorem trit_tail (x : Trits r) (hr : 0 < r) (hb : 16 ≤ b) :
    chance (fun y ↦ 4 * Real.sqrt (r*b) ≤ |tritSum x y|) ≤ (2 : ℝ)^(-b)/4 := by
  let P (s : ℝ) (y : Trits r) := 4 * Real.sqrt (r*b) ≤ s * tritSum x y
  refine (chance_mono ?_).trans ((chance_union (P 1) (P (-1))).trans
    ((add_le_add (trit_side x hr hb (s := 1) (by norm_num))
      (trit_side x hr hb (s := -1) (by norm_num))).trans ?_))
  · intro y h
    simpa [P,abs_eq_max_neg,le_max_iff] using h
  rw [le_div_iff₀ (by norm_num),Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ = 8 * Real.exp (-8*b) := by ring
    _ ≤ Real.exp 8 * Real.exp (-8*b) := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp 8]) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; nlinarith [Real.log_two_lt_d9]

theorem trit_central (hr : 0 < r) (hb : 16 ≤ b)
    (u v : Trits r → Bits (r*12))
    (he : ∀ x y, overlap (u x) (v y) = ∑ i, tritExponent (x i) (y i)) :
    chance (fun xy : Trits r × Trits r ↦ weight (intersection (u xy.1) (v xy.2)) ∉
      central (r*12) (Real.sqrt ((↑(r*12 : ℕ) : ℝ)*b))) ≤ (2 : ℝ)^(-b)/4 := by
  rw [chance_product (fun x y ↦ weight (intersection (u x) (v y)) ∉
    central (r*12) (Real.sqrt ((↑(r*12 : ℕ) : ℝ)*b)))]
  refine le_trans (avg_mono ?_) (avg_const (Ω := Trits r) _).le
  intro x
  refine (chance_mono ?_).trans (trit_tail x hr hb)
  intro y h
  by_contra! h'
  apply h
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change |4 * (overlap (u x) (v y) : ℝ) - ↑(r*12 : ℕ)| ≤ _
  have hH : Real.sqrt (r*b) ≤ Real.sqrt (r*12*b) :=
    Real.sqrt_le_sqrt (by nlinarith [show 0 ≤ (r : ℝ)*b by positivity])
  rw [he, abs_le]
  rw [abs_lt, tritSum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h'
  push_cast
  constructor <;> linarith [Real.sqrt_nonneg ((r : ℝ)*b)]

end SparseCounting
