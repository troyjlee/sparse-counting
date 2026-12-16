import SparseCounting.NearCoins
import SparseCounting.NearFeatures
import SparseCounting.NearMajority
import SparseCounting.LemmaFive

/-!
# Six parity masks and a single polynomial per vote

An exact nonempty answer vector has an unbiased parity. The same
polynomial can be used for all six parities. Its errors are charged
once for all positions, before considering the masks.
-/

noncomputable section
open Finset
namespace SparseCounting.Nearest
open Expansion

variable {d g h r : ℕ}

theorem sketch_zero (v : Fin g → K) {j : Fin g} (hj : v j = 1) :
    chance (fun ξ ↦ sketch ξ v = 0) = 1/2 := by
  let e := Equiv.addRight (Pi.single j 1 : Mask g)
  have he (ξ : Mask g) : sketch (e ξ) v = sketch ξ v + 1 := by
    simp only [sketch, e, Equiv.coe_addRight, Pi.add_apply, add_mul, sum_add_distrib]
    apply congrArg (_ + ·)
    rw [sum_eq_single j]
    · simp [hj]
    · intro i _ hi
      simp [hi]
    · simp
  have hz : ∀ a : K, a+1 = 0 ↔ ¬a = 0 := by decide
  have hc := chance_equiv e (fun ξ ↦ sketch ξ v = 0)
  simp only [he,hz] at hc
  rw [chance_compl] at hc
  linarith

abbrev Masks (g : ℕ) := Fin 6 → Mask g

def alarm (v : Fin g → K) (ξ : Masks g) : Prop := ∃ k, sketch (ξ k) v ≠ 0

def hit (x : Bits d) (Y : Fin g → Bits d) (t : Fin (d+1)) : Prop :=
  ∃ j, distance x (Y j) ≤ t

theorem alarm_error (x : Bits d) (Y : Fin g → Bits d) (t : Fin (d+1)) :
    chance (fun ξ ↦ alarm (fun j ↦ threshold t (distance x (Y j))) ξ ≠ hit x Y t) ≤
      1/64 := by
  by_cases h : hit x Y t
  · obtain ⟨j,hj⟩ := h
    have he : threshold t (distance x (Y j)) = 1 := ite_eq_left hj
    simp only [ne_eq, eq_iff_iff, show hit x Y t from ⟨j,hj⟩, iff_true,
      alarm, not_exists, not_not]
    rw [chance_all (fun ξ ↦ sketch ξ (fun i ↦ threshold t (distance x (Y i))) = 0),
      sketch_zero (fun i ↦ threshold t (distance x (Y i))) (j := j) he]
    norm_num
  · have hz (j) : threshold t (distance x (Y j)) = 0 := ite_eq_right fun hj ↦ h ⟨j,hj⟩
    rw [chance_false]
    · norm_num
    · intro ξ
      simp [h, alarm, sketch, hz]

variable (B : Program 2 d)

abbrev Trial (g : ℕ) := Bits B.coins.seed × Masks g

def sample (u : Bits B.coins.seed) := (B.run (B.coins.draw u)).1

def Accurate (g : ℕ) : Prop := ∀ z, 100 * (g : ℝ) * B.error z ≤ 1

theorem simultaneous (hg : 0 < g) (ha : Accurate B g) (z : Fin g → Bits d) :
    chance (fun u ↦ ∃ j, ¬ (sample B u).Correct (z j)) ≤ 1/50 := by
  have hgp : (0:ℝ) < g := by exact_mod_cast hg
  have he (j) : chance (fun i ↦ ¬ (B.run i).1.Correct (z j)) ≤ 1 / (100 * (g:ℝ)) := by
    have hx := ha (z j)
    rw [Program.error, B.law (fun i ↦ flag (¬(B.run i).1.Correct (z j)))] at hx
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hx
  refine (B.coins.draw_bound (fun i ↦ ∃ j, ¬(B.run i).1.Correct (z j))).trans ?_
  refine (mul_le_mul_of_nonneg_left (chance_exists_le
    (fun j i ↦ ¬(B.run i).1.Correct (z j)) he) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [Fintype.card_fin]
  field_simp
  ring

def test (X : Fin h → Bits d) (Y : Fin h → Fin g → Bits d)
    (i b : Fin h) (t : Fin (d+1)) (w : Trial B g) : Prop :=
  ∃ k, product (sample B w.1) t X Y (w.2 k) i b ≠ 0

theorem test_error (hg : 0 < g) (ha : Accurate B g) (X : Fin h → Bits d)
    (Y : Fin h → Fin g → Bits d) (i b : Fin h) (t : Fin (d+1)) :
    chance (fun w ↦ test B X Y i b t w ≠ hit (X i) (Y b) t) ≤ 1/16 := by
  let z (j) := difference (X i) (Y b j)
  refine le_trans (chance_product_union
    (fun u ↦ ∃ j, ¬ (sample B u).Correct (z j))
    (fun ξ ↦ alarm (fun j ↦ threshold t (distance (X i) (Y b j))) ξ ≠
      hit (X i) (Y b) t) ?_) ?_
  · intro w hw
    refine or_iff_not_imp_left.mpr ?_
    intro good
    push Not at good
    have he (j) := (sample B w.1).read_correct (threshold t) (good j)
    unfold test at hw
    unfold z at he
    simp only [product_apply, he] at hw
    exact hw
  · exact (add_le_add (simultaneous B hg ha z) (alarm_error (X i) (Y b) t)).trans
      (by norm_num)

end SparseCounting.Nearest
