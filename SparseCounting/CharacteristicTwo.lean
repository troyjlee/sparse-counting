import SparseCounting.TernaryReduction
import SparseCounting.FieldRank
import SparseCounting.CubeRoot

/-!
# Majority of ANDs in characteristic two

Pass to an algebraic closure, apply the ternary Fourier estimate and
pull the bound back to the original rank budget.
-/

noncomputable section
namespace SparseCounting
variable {K : Type} [Field K]

theorem trit_bit_lower [CharP K 2] {ζ : K} (hz : ζ^3 = 1)
    (hw : TensorRigidity (tritTable ζ)) : BitLower (majAnd K) := by
  obtain ⟨N,L,hl,hm⟩ := rank_masks 2 K
  have hη : 0 < comparisonFactor L := by unfold comparisonFactor; positivity
  obtain ⟨T,ht⟩ := amplification hη
  refine ⟨48*(N+16), 5376*((Nat.clog 2 L : ℝ)+T+1), by positivity, ?_⟩
  intro n a d hn ha hu h
  let r := n/48
  have hr : 16 ≤ r := by unfold r; omega
  obtain ⟨b,hb,hbr,hba,hs⟩ := reduction_scale (by decide : 1 ≤ 96) hr (by unfold r; omega) ha hu
  obtain ⟨q,v,hv,hc,hp⟩ := hm (r*12) b (by unfold r; omega) hb
  have hM := ht (binary_majAnd _ _) (by positivity) ((error_third ha).trans (by norm_num)) h
  have hW := trit_from_majority hz (by unfold r; omega : 4*(r*12) ≤ n) (by omega)
    hb hc hp hM (by positivity) (comparison_error hl hba)
  have hlow := hw r b _ hb hbr hW
  rw [Nat.cast_pow,Nat.cast_ofNat,log_two_pow] at hlow
  push_cast at hlow hs
  have hdiff := trit_gap (Nat.clog 2 L + ((T : ℝ)*(d+1) + 1)) (by linarith : 0 ≤ b)
    hv (by linarith)
  refine hs.trans ?_
  nlinarith [show (0 : ℝ) ≤ (Nat.clog 2 L : ℝ)*d by positivity]

/-- Ternary specialization of the estimate over the splitting field.
TernaryPrice.lean derives it from rectangle geometry. -/
def TernaryRigidity (K : Type) [Field K] : Prop :=
  ∀ ζ : AlgebraicClosure K, ζ^3 = 1 → ζ ≠ 1 → TensorRigidity (tritTable ζ)

theorem majAnd_two_lower [CharP K 2] (hw : TernaryRigidity K) : LogRankLower (majAnd K) := by
  obtain ⟨ζ,hz,hne⟩ := cube_root_exists (AlgebraicClosure K)
  obtain ⟨N,C,hC,h⟩ := (trit_bit_lower hz (hw ζ hz hne)).to_log
  exact ⟨N,C,hC,fun n a R hn ha hu hp ↦
    h n a R hn ha hu (hp.extend_majAnd (algebraMap K (AlgebraicClosure K)))⟩

theorem majAnd_two_bounds [CharP K 2] (hw : TernaryRigidity K) : SharpRank (majAnd K) := by
  obtain ⟨C,hC,h⟩ := rank_upper 2 K
  refine ⟨(majAnd_two_lower hw).measure (binary_majAnd _), C,hC,?_⟩
  intro n a ha
  obtain ⟨d,hd,hm,_⟩ := h n a ha
  exact ⟨d,hd,hm.to_measure⟩

end SparseCounting
