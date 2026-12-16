import SparseCounting.MaskScale
import SparseCounting.WalshReduction

/-!
# Joint masks with a constant number of candidates per residue
-/

noncomputable section
namespace SparseCounting
variable {r j p : ℕ} {b : ℝ}

theorem mask_precision (r : ℕ) (hb : 16 ≤ b) :
    Real.sqrt r * Real.sqrt ⌈b+2⌉₊ ≤ 2 * Real.sqrt (r*b) := by
  have hh : (⌈b+2⌉₊ : ℝ) ≤ 4*b := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ b+2)]
  rw [← Real.sqrt_mul (by positivity)]
  calc
    _ ≤ Real.sqrt (2^2 * (r*b)) :=
      Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg r)])
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

theorem mask_size {d e : ℕ} {H : ℝ}
    (hj : 28 * (12 + 32*(j : ℝ) + 4101) * modDegree p * p ≤ (↑(2^j : ℕ) : ℝ))
    (hu : (↑(2^j : ℕ) : ℝ) * (p : ℝ)^e ≤ p * H)
    (hd : (d : ℝ) ≤ modDegree p * (p : ℝ)^e) (hp : 0 < p) :
    28 * (↑((Nat.log 2 (modCutoff j) + 4101) * d : ℕ) : ℝ) ≤ H := by
  rw [modCutoff_log]
  push_cast
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < p by positivity)
  calc
    _ ≤ (p : ℝ) * (28 * ((12+32*j+4101) * (modDegree p * (p : ℝ)^e))) := by gcongr
    _ = (28 * (12+32*j+4101) * modDegree p * p) * (p : ℝ)^e := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hj (by positivity)).trans hu

theorem rank_masks (p : ℕ) [hp : Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    ∃ N L : ℕ, 0 < L ∧ ∀ (r : ℕ) (b : ℝ), N ≤ r → 16 ≤ b →
      ∃ q v : ℕ, 28 * (v : ℝ) ≤ Real.sqrt (r*b) ∧
        (∀ s, (candidates (central r (Real.sqrt (r*b))) q s).card ≤ L) ∧
        HasMasks K r q ((2 : ℝ)^(-b)/4) (2^v) := by
  obtain ⟨j,hj⟩ := mask_scale p
  let B := 2^j
  refine ⟨B^2,20*B+1,by omega,?_⟩
  intro r b hr hb
  have hB : (B : ℝ) ≤ Real.sqrt (r*b) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact (show (B : ℝ)^2 ≤ r by exact_mod_cast hr).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  obtain ⟨e,hl,hu⟩ := mask_power hp.out.one_lt (by unfold B; positivity) hB
  have ha : 1 ≤ ⌈b+2⌉₊ := Nat.ceil_pos.mpr (by linarith)
  obtain ⟨d,hd,hP⟩ := small_modulus (n := r) (p := p) ha e j
    ((mask_precision r hb).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl (by norm_num)))
  obtain ⟨Ω,fi,ne,P,hs,_,he⟩ := hP.real_error (a := b+2)
  let φ := ZMod.castHom (dvd_refl p) K
  refine ⟨p^e,_,mask_size hj hu hd hp.out.pos,?_,Ω,fi,ne,fun i ↦ (P i).map φ,hs,?_⟩
  · apply candidate_count r (pow_pos hp.out.pos _)
    simpa only [Nat.cast_pow] using hl
  · intro z
    refine (chance_mono (fun i hi hgood ↦ hi (hgood.map φ))).trans ((he z).trans_eq ?_)
    rw [neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) 2]
    norm_num
    ring

end SparseCounting
