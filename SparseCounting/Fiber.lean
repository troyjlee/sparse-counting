import SparseCounting.OverlapBand

/-!
# Bounding the number of candidates per residue

Translate the quotients by the first quotient in the fiber. This
injects every nonempty fiber into a fixed interval of integers.
-/

noncomputable section
open Finset
namespace SparseCounting
variable {r q B : ℕ} {H : ℝ}

def candidates (I : Finset (Fin (r+1))) (q s : ℕ) := I.filter fun j ↦ j.val % q = s

theorem central_width (h : H ≤ B * (q : ℝ)) {i j : Fin (r+1)}
    (hi : i ∈ central r H) (hj : j ∈ central r H) : i.val ≤ j.val + 20*B*q := by
  have hu := (abs_le.mp (mem_filter.mp hi).2).2
  have hl := (abs_le.mp (mem_filter.mp hj).2).1
  have hw : (i.val : ℝ) ≤ j.val + 20*(B : ℝ)*q := by linarith
  exact_mod_cast hw

theorem candidate_count (r : ℕ) (hq : 0 < q) (h : H ≤ B * (q : ℝ)) (s : ℕ) :
    (candidates (central r H) q s).card ≤ 20*B+1 := by
  let S := candidates (central r H) q s
  change S.card ≤ _
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    have hm : m ∈ S := min'_mem _ _
    have hmin (i : Fin (r+1)) (hi : i ∈ S) : m.val/q ≤ i.val/q :=
      Nat.div_le_div_right (show m.val ≤ i.val from S.min'_le i hi)
    rw [← card_range (20*B+1)]
    apply card_le_card_of_injOn (fun i : Fin (r+1) ↦ i.val/q - m.val/q)
    · intro i hi
      apply mem_range.mpr
      have hw := central_width h (mem_filter.mp (show i ∈ S from hi)).1 (mem_filter.mp hm).1
      have hu := Nat.div_le_div_right (c := q) hw
      rw [Nat.add_mul_div_right _ _ hq] at hu
      change i.val/q - m.val/q < 20*B+1
      omega
    · intro i hi j hj he
      have hq' : i.val/q = j.val/q := by
        have := hmin i hi
        have := hmin j hj
        change i.val/q - m.val/q = j.val/q - m.val/q at he
        omega
      have hr : i.val%q = j.val%q :=
        (mem_filter.mp (show i ∈ S from hi)).2.trans (mem_filter.mp (show j ∈ S from hj)).2.symm
      apply Fin.ext
      exact (Nat.mod_add_div i.val q).symm.trans (by rw [hr,hq',Nat.mod_add_div])
  · simp [not_nonempty_iff_eq_empty.mp hS]

end SparseCounting
