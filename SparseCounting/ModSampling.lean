import SparseCounting.ModWindows

/-!
# Combining residue lookups with a count predictor on a sample

The sample uses its own fixed cutoff. The outer cutoff may be larger,
which matters when the modulus is small.
-/

namespace SparseCounting.Layout

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
variable {n m p T W k e d E : ℕ} [hp : Fact p.Prime]

theorem mod_sample (hT : 2 ≤ T) (hW : W ≤ T) (hn : n ≤ 2^k)
    (σ : Ω → Equiv.Perm (Fin n)) (x : Ω → Fin m → Fin n)
    (a : Fin (m+1) → (dyadic p T k).plan.Slot → ℕ)
    (r : (dyadic p T k).plan.Slot → ℕ) (hr : r (dyadic p T k).plan.mainSlot = e)
    (hw : ∀ z, 2 * E * failures (fun i ↦
      ¬ (dyadic p T k).InSideWindows p (padding hn (σ i)) (a (weight (z ∘ x i))) r z) ≤
        Fintype.card Ω)
    (hP : Predicts p W m (2 * E) d) :
    PredictsMod p T n (p^e) E (d + readCost p r) := by
  obtain ⟨Δ, fi, ne, P, hs, hd, he⟩ := hP
  choose Q hqs hqd hqe using fun i t ↦ mod_window_table (p := p) hT hn (σ i) (a t) r hr
  choose R hrs hrd hre using fun ω : Ω × Δ ↦
    Table.compose (P ω.2) (x ω.1) (Q ω.1) (hd ω.2) (hqs ω.1) (hqd ω.1)
  refine ⟨Ω × Δ, inferInstance, inferInstance, R, ?_, hrd, ?_⟩
  · intro ω
    rw [Nat.mul_add, pow_add]
    refine (hrs ω).trans (Nat.mul_le_mul_right _ ((hs ω.2).trans ?_))
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right d
      (Nat.add_le_add_right (Nat.log_mono_right hW) _))
  · intro z
    refine failures_pair _ _ _ ?_ (hw z) (fun i ↦ he (z ∘ x i))
    intro i j hb
    refine or_iff_not_imp_left.mpr fun hg hc ↦ hb ?_
    have hq := (Table.correctMod_iff _ _ _).mp (hqe i _ z (not_not.mp hg))
    apply (Table.correctMod_iff _ _ _).mpr
    exact fun t ↦ (hre (i,j) z hc t).trans (hq t)

end SparseCounting.Layout
