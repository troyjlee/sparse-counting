import SparseCounting.ExpansionTime
import SparseCounting.Average

/-!
# A fixed number of fair bits for one counting program

Number the outcomes by mixed radix using the product tree of the
program. Round its cardinality up to a power of two, then wrap the
extra interval back onto an initial segment. Every fiber has size at
most two. For threshold tests the factor of two is affordable.
-/

noncomputable section
open Finset
namespace SparseCounting.Expansion.Source

variable {Ω : Type}

def numbering : {X : Type} → Source X → Σ q : ℕ, Fin q ≃ X
  | _, unit => ⟨1, Equiv.ofUnique _ _⟩
  | _, roll q _ => ⟨q, Equiv.refl _⟩
  | _, pair a b => ⟨a.numbering.1 * b.numbering.1, finProdFinEquiv.symm.trans
      (a.numbering.2.prodCongr b.numbering.2)⟩
  | _, rename a e _ => ⟨a.numbering.1, a.numbering.2.trans e⟩

theorem numbering_bounds (s : Source Ω) :
    0 < s.numbering.1 ∧ s.numbering.1 ≤ 2^s.charge := by
  induction s with
  | unit => simp [numbering, charge]
  | roll q h =>
    refine ⟨h, (Nat.le_pow_clog (by decide : 1 < 2) q).trans ?_⟩
    simp only [charge]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | pair a b ha hb =>
    simp only [numbering, charge, pow_add]
    exact ⟨Nat.mul_pos ha.1 hb.1, Nat.mul_le_mul ha.2 hb.2⟩
  | rename a e c ha =>
    simp only [numbering, charge]
    exact ⟨ha.1, ha.2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

def seed (s : Source Ω) := Nat.clog 2 s.numbering.1

theorem seed_le (s : Source Ω) : s.seed ≤ s.charge :=
  Nat.clog_le_of_le_pow s.numbering_bounds.2

theorem space (s : Source Ω) : s.numbering.1 ≤ 2^s.seed ∧ 2^s.seed ≤ 2*s.numbering.1 := by
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  have hp := s.numbering_bounds.1
  by_cases h : s.numbering.1 = 1
  · simp [seed,h]
  exact (root_padding (by omega : 2 ≤ s.numbering.1)).le

def embed (s : Source Ω) (u : Bits s.seed) : Fin 2 × Ω :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) s.numbering.2)
    (finProdFinEquiv.symm (Fin.castLE s.space.2 (binary _ u)))

def draw (s : Source Ω) (u : Bits s.seed) := (s.embed u).2

theorem embed_inj (s : Source Ω) : Function.Injective s.embed := by
  intro u v he
  unfold embed at he
  exact (binary _).injective (Fin.ext (congrArg (@Fin.val (2*s.numbering.1)) (finProdFinEquiv.symm.injective
    ((Equiv.prodCongr (Equiv.refl (Fin 2)) s.numbering.2).injective he))))

theorem draw_bound [Fintype Ω] (s : Source Ω) (bad : Ω → Prop) :
    chance (fun u ↦ bad (s.draw u)) ≤ 2 * chance bad := by
  classical
  let f (w : Fin 2 × Ω) := flag (bad w.2)
  have hs : (∑ u, f (s.embed u)) ≤ ∑ w, f w := by
    rw [← sum_image s.embed_inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ flag_nonneg _)
  have hc : Fintype.card Ω = s.numbering.1 := by
    rw [← Fintype.card_congr s.numbering.2, Fintype.card_fin]
  have hpos : (0:ℝ) < Fintype.card Ω := by
    rw [hc]; exact_mod_cast s.numbering_bounds.1
  have hle : (Fintype.card Ω : ℝ) ≤ Fintype.card (Bits s.seed) := by
    rw [hc, Fintype.card_congr (binary _), Fintype.card_fin]
    exact_mod_cast s.space.1
  rw [Fintype.sum_prod_type] at hs
  simp only [f, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
  unfold chance avg draw
  rw [← mul_div_assoc]
  exact div_le_div₀ (mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ flag_nonneg _)) hs hpos hle

end SparseCounting.Expansion.Source
