import SparseCounting.TernaryTail
import SparseCounting.CharacterRank

/-!
# The ternary Fourier target from majority of ANDs

The code has 12 bits per trit. Its centered exponent is zero when
the product vanishes, and is otherwise plus or minus one.
-/

noncomputable section
open Matrix Finset
namespace SparseCounting
variable {K : Type} [Field K] {ζ : K} {r n q L d v : ℕ} {ε b : ℝ}

def tritTable (ζ : K) : Matrix Trit Trit K :=
  Matrix.of fun x y ↦ ζ^(x.val*y.val)

theorem trit_phase (hz : ζ^3 = 1) (x y : Trit) :
    ζ^tritExponent x y = tritTable ζ x y := by
  have h (j : ℕ) : ζ^(j%3) = ζ^j := by
    calc
      _ = ζ^(j%3 + 3 * (j/3)) := by rw [pow_add,pow_mul,hz,one_pow,mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  rw [← h (tritExponent x y), (trit_bounds x y).2,h]
  rfl

theorem trit_from_majority (hz : ζ^3 = 1) (hn : 4*(r*12) ≤ n) (hr : 1 ≤ r)
    (hb : 16 ≤ b) (hc : ∀ s, (candidates
      (central (r*12) (Real.sqrt ((↑(r*12 : ℕ) : ℝ)*b))) q s).card ≤ L)
    (hp : HasMasks K (r*12) q ((2 : ℝ)^(-b)/4) (2^v))
    (hm : PRankLE (majAnd K n) ε (2^d)) (he : 0 ≤ ε)
    (hcost : (L : ℝ) * (ε+ε) ≤ (2 : ℝ)^(-b)/2) :
    UniformRankLE (tensorTable (tritTable ζ) r) ((2 : ℝ)^(-b))
      (2^(v + Nat.clog 2 L + (d+1))) := by
  obtain ⟨u,w,hu⟩ := exponent_code tritExponent (fun x y ↦ (trit_bounds x y).1) r
  have ht : (Matrix.of fun x y ↦ ζ^overlap (u x) (w y)) = tensorTable (tritTable ζ) r := by
    ext x y
    rw [of_apply,hu,tensorTable,of_apply,← prod_pow_eq_pow_sum]
    exact prod_congr rfl (fun _ _ ↦ trit_phase hz _ _)
  obtain ⟨M,hR,hE⟩ := function_reduction (r := r*12) u w (fun j ↦ ζ^j)
    hn (by omega) (trit_central hr hb u w hu) hc hp hm he (by positivity)
  rw [← ht]
  refine ⟨M,hR.trans ?_,hE.trans (by linarith)⟩
  rw [pow_add,pow_add,mul_assoc,pow_succ,mul_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _))

theorem trit_gap (H : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hv : 28 * (v : ℝ) ≤ Real.sqrt ((↑(r*12 : ℕ) : ℝ)*b))
    (hl : Real.sqrt (r*b) ≤ 7*(v+H)) :
    Real.sqrt (r*b) ≤ 56*H := by
  have h0 : (0 : ℝ) ≤ r*b := by positivity
  have hs : Real.sqrt ((↑(r*12 : ℕ) : ℝ)*b) ≤ 7/2 * Real.sqrt (r*b) := by
    push_cast
    have hu := Real.sq_sqrt (show (0 : ℝ) ≤ r*12*b by positivity)
    have h := Real.sq_sqrt h0
    nlinarith [Real.sqrt_nonneg ((r : ℝ)*b)]
  linarith

end SparseCounting
