import SparseCounting.SymbolTest

/-!
# Constant-error amplification for a fixed finite alphabet
-/

noncomputable section
open Matrix Finset
namespace SparseCounting

theorem alphabet_amplification {K : Type} [Field K] (S : Finset K) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, ∀ {α β : Type} [Fintype α] [Fintype β] {F : Matrix α β K} {d : ℕ},
      (∀ x y, F x y ∈ S) → PRankLE F (4/9) (2^d) → PRankLE F η (2^(L*(d+1))) := by
  let δ := η / (S.card+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨A,ha⟩ := amplification hd
  refine ⟨Nat.clog 2 S.card + A*(S.card+1),?_⟩
  intro α β _ _ F d hf hp
  let e := A*((d+1)*S.card+1)
  have h (t : K) (_ : t ∈ S) : PRankLE (t • symbolMatrix F t) (δ*(4/9)) (2^e) :=
    (ha (binary_symbol _ _) (by norm_num) le_rfl (hp.symbol hf t)).scale t
  have hu := prank_sum S (fun t ↦ t • symbolMatrix F t) h
  rw [sum_symbol hf] at hu
  refine hu.mono ?_ ?_
  · calc
      _ ≤ (S.card+1)*δ := by
        have hc := mul_le_mul_of_nonneg_left (show δ*(4/9) ≤ δ by linarith) (Nat.cast_nonneg S.card)
        linarith
      _ = η := by unfold δ; field_simp
  · refine (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) S.card)).trans ?_
    rw [← pow_add]
    refine Nat.pow_le_pow_right (by decide) ?_
    unfold e
    nlinarith [Nat.zero_le (A*d), Nat.zero_le (Nat.clog 2 S.card*d)]

end SparseCounting
