import SparseCounting.Conditioning
import SparseCounting.LemmaFour

/-!
# Splitting a root entry into four block sums

The same permutation is used in all four parts. The domination lemma
will be applied to each part individually.
-/
noncomputable section
open Finset MeasureTheory ProbabilityTheory
namespace SparseCounting

variable {n k : ℕ}

def quarterSize (k : ℕ) := 2 ^ (k - half k - 2)

theorem quarter_mul (hk : 4 ≤ k) : 4 * quarterSize k = blocks k := by
  change 2^2 * 2^(k - half k - 2) = 2^(k - half k)
  rw [← pow_add, Nat.add_sub_of_le (by unfold half; omega : 2 ≤ k - half k)]

def quarterIndex (hk : 4 ≤ k) : Fin 4 × Fin (quarterSize k) ≃ Fin (blocks k) :=
  finProdFinEquiv.trans (finCongr (quarter_mul hk))

def quarter (hk : 4 ≤ k) (q : Fin 4) : Finset (Fin (blocks k)) :=
  univ.image fun j ↦ quarterIndex hk (q, j)

theorem sum_quarters (hk : 4 ≤ k) (f : Fin (blocks k) → ℕ) :
    ∑ q, ∑ i ∈ quarter hk q, f i = ∑ i, f i := by
  rw [← Equiv.sum_comp (quarterIndex hk) f, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro q _
  exact Finset.sum_image ((quarterIndex hk).injective.comp (Prod.mk_right_injective q)).injOn

theorem padding_perm (hn : n ≤ 2 ^ k) (σ : Equiv.Perm (Fin n)) (z : Bits n) (i : Fin (2^k)) :
    wire (padding hn σ i) z = wire (padding hn 1 i) (z ∘ σ) := by
  unfold padding
  simp only [Function.comp_apply]
  cases ((finSumFinEquiv (m := n) (n := 2^k - n)).trans
    (finCongr (Nat.add_sub_of_le hn))).symm i <;> rfl

namespace Layout

def observation (L : Layout k) (hn : n ≤ 2^k) (j : L.plan.Slot) (z : Bits n) : ℝ :=
  L.value (padding hn 1) j z

theorem perm_observation (L : Layout k) (hn : n ≤ 2^k) (j : L.plan.Slot)
    (σ : Equiv.Perm (Fin n)) (z : Bits n) :
    (L.value (padding hn σ) j z : ℝ) = L.observation hn j (z ∘ σ) := by
  unfold observation value
  simp_rw [padding_perm hn σ]

variable [NeZero n]

def Quartered (z : Bits n) (f : Bits n → ℝ) (s : ℝ) : Prop :=
  ∃ g : Fin 4 → Bits n → ℝ, (∀ y, f y = ∑ q, g q y) ∧
    ∀ q, CenteredMGF (productLaw z n) (g q) s ∧
      ∃ S : Finset (Fin n), 2 * S.card ≤ n ∧ ∀ x y, agrees S x y → g q x = g q y

theorem block_support (A : Layout (half k)) (hn : n ≤ 2^k) (hu : 2^k ≤ 2*n)
    (hk : 4 ≤ k) (M : ℕ) (b : Bool) (j : A.plan.Slot) (q : Fin 4) :
    ∃ S : Finset (Fin n), 2 * S.card ≤ n ∧ ∀ x y : Bits n, agrees S x y →
      A.blockSum M b j (quarter hk q) (fun i ↦ wire (padding hn 1 i) x) =
      A.blockSum M b j (quarter hk q) (fun i ↦ wire (padding hn 1 i) y) := by
  let U := quarter hk q ×ˢ (univ : Finset (Fin (2 ^ half k)))
  let idx := fun a ↦ (padding hn 1 (blockIndex k a)).getD 0
  refine ⟨U.image idx, ?_, ?_⟩
  · have hq : (quarter hk q).card ≤ quarterSize k :=
      card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])
    have h : 4 * (U.image idx).card ≤ 2 ^ k := by
      refine (Nat.mul_le_mul_left 4 (card_image_le (s := U))).trans ?_
      rw [show U.card = (quarter hk q).card * 2 ^ half k by simp [U],
        ← Nat.mul_assoc, ← blocks_mul k]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hq).trans_eq (quarter_mul hk))
    omega
  intro x y ha
  apply sum_congr rfl
  intro i hi
  have he (r : Fin (2 ^ half k)) :
      wire (padding hn 1 (blockIndex k (i, r))) x = wire (padding hn 1 (blockIndex k (i, r))) y := by
    have hxy := ha (idx (i, r)) (mem_image_of_mem idx (mem_product.mpr ⟨hi, mem_univ _⟩))
    unfold idx at hxy
    cases h : padding hn 1 (blockIndex k (i, r)) <;> simp [h, wire] at hxy ⊢
    rw [hxy]
  rw [funext he]

theorem split_quartered {A : Layout (half k)} (hn : n ≤ 2^k) (hu : 2^k ≤ 2*n) (hk : 4 ≤ k)
    (z : Bits n) (ha : HasScales (productLaw z n) A) {M : ℕ} (hM : 0 < M)
    (j : (split k M hM A).plan.Slot) :
    Quartered z ((split k M hM A).observation hn j) ((split k M hM A).plan.sigma k j) := by
  change Bool × A.plan.Slot at j
  obtain ⟨b,j⟩ := j
  let X := fun i ↦ wire (padding hn 1 i)
  let g (q : Fin 4) (y : Bits n) : ℝ := A.blockSum M b j (quarter hk q) (fun i ↦ X i y)
  refine ⟨g, ?_, ?_⟩
  · intro y
    change ((split k M hM A).entry (b, j) (fun i ↦ X i y) : ℝ) = _
    rw [split_entry]
    unfold g blockSum
    rw [← Nat.cast_sum, sum_quarters hk]
  intro q
  have hi : iIndepFun (fun (i : Fin n) (y : Bits n) ↦ y i) (productLaw z n) :=
    iIndepFun_pi (μ := fun _ ↦ bitLaw z) (X := fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  refine ⟨partial_mgf ha hM X (fun _ ↦ measurable_of_countable _)
    (padding_indep hn 1 hi) (fun _ ↦ wire_le _) b j (quarter hk q), ?_⟩
  obtain ⟨S, hs, he⟩ := block_support A hn hu hk M b j q
  exact ⟨S, hs, fun x y h ↦ congrArg Nat.cast (he x y h)⟩

theorem dyadic_quartered {p T : ℕ} [hp : Fact p.Prime]
    (hn : n ≤ 2^k) (hu : 2^k ≤ 2*n) (hk : 4 ≤ k) (ht : T < 2^k) (z : Bits n) :
    ∀ j : (dyadic p T k).plan.Slot, Quartered z ((dyadic p T k).observation hn j)
      ((dyadic p T k).plan.sigma k j) := by
  rw [dyadic, dite_eq_left (And.intro (by omega : 1 < k) ht)]
  exact split_quartered hn hu hk z (dyadic_scales p T (half k)) (Nat.pow_pos hp.out.pos)

end Layout
end SparseCounting
