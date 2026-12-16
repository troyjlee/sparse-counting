import SparseCounting.ShortGreedy

/-!
# Counting the rows of the sparse product

A pattern has free inner coordinates at its holes. The other coordinates
each carry one of two tags and have a free output digit.
-/

noncomputable section
open Finset
namespace SparseCounting.Short

abbrev Pattern (m : ℕ) := Word m (Option F)
variable {m : ℕ}

def holes (s : Pattern m) := univ.filter fun i ↦ s i = none
def free (s : Pattern m) := (holes s)ᶜ
def layer (m t : ℕ) := univ.filter fun s : Pattern m ↦ #(holes s) = t

theorem hole_iff {s : Pattern m} {i} : i ∈ holes s ↔ s i = none := by simp [holes]

def paint (T : Finset (Fin m)) (x : Vec m) : Pattern m :=
  fun i ↦ if i ∈ T then none else some (x i)

theorem paint_holes (T : Finset (Fin m)) (x : Vec m) : holes (paint T x) = T := by
  ext i
  simp [hole_iff, paint]

theorem layer_fiber (t : ℕ) (T : Finset (Fin m)) (ht : #T = t) :
    #((layer m t).filter fun s ↦ holes s = T) = 2^(m-t) := by
  let S := (layer m t).filter fun s ↦ holes s = T
  let e : ↥(cube Tᶜ) ≃ ↥S := {
    toFun := fun x ↦ ⟨paint T x.val, by simp [S,layer,paint_holes,ht]⟩
    invFun := fun y ↦ ⟨fun i ↦ (y.val i).getD 0, by
      apply mem_cube.mpr
      intro i hi
      have hh := (mem_filter.mp y.property).2
      have hm : i ∈ T := by simpa using hi
      rw [← hh] at hm
      simp [hole_iff.mp hm]⟩
    left_inv := by
      intro x
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ T
      · simp [paint, hi, mem_cube.mp x.property i (by simp [hi])]
      · simp [paint, hi]
    right_inv := by
      intro y
      apply Subtype.ext
      funext i
      have hh : i ∈ T ↔ y.val i = none := by rw [← (mem_filter.mp y.property).2, hole_iff]
      change paint T _ i = _
      unfold paint
      cases h : y.val i <;> simp [hh,h] }
  simpa only [Fintype.card_coe, cube_card, card_compl, Fintype.card_fin, ht, S] using
    Fintype.card_congr e.symm

theorem layer_card (m t : ℕ) : #(layer m t) = m.choose t * 2^(m-t) := by
  have h : Set.MapsTo (@holes m) (↑(layer m t)) (↑(powersetCard t (univ : Finset (Fin m)))) :=
    by
      intro s hs
      change s ∈ layer m t at hs
      change holes s ∈ powersetCard t (univ : Finset (Fin m))
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hs).2⟩
  rw [card_eq_sum_card_fiberwise h]
  refine (sum_congr rfl fun T hT ↦ layer_fiber t T (mem_powersetCard.mp hT).2).trans ?_
  simp [card_powersetCard]

def mass (m k : ℕ) := m.choose k * 4^(m-k)

theorem mass_step {k : ℕ} (h : k < m) :
    mass m (k+1) * (4*(k+1)) = mass m k * (m-k) := by
  unfold mass
  rw [show m-k = m-(k+1)+1 by omega, pow_succ, ← show m-k = m-(k+1)+1 by omega]
  have he := Nat.choose_succ_right_eq m k
  linear_combination (norm := ring) 4 * 4^(m-(k+1)) * he

theorem mass_peak (t k : ℕ) (h : k ≤ 5*t) : mass (5*t) k ≤ mass (5*t) t := by
  rcases le_total k t with hl|hl
  · have step (i) (hi : i < t) : mass (5*t) i ≤ mass (5*t) (i+1) := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 4*(i+1))
      rw [mass_step (by omega)]
      exact Nat.mul_le_mul_left _ (by omega)
    clear h
    induction hl using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact (step i hi).trans ih
  · induction k, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      refine le_trans ?_ (ih (by omega))
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 4*(i+1))
      rw [mass_step (by omega)]
      exact Nat.mul_le_mul_left _ (by omega)

theorem peak_volume (t : ℕ) :
    5^(5*t) ≤ (5*t+1) * mass (5*t) t := by
  have he : 5^(5*t) = ∑ i ∈ range (5*t+1), mass (5*t) i := by
    simpa [mass,mul_comm] using add_pow (1:ℕ) 4 (5*t)
  rw [he]
  exact (sum_le_sum (fun i hi ↦ mass_peak t i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans_eq
    (by simp)

end SparseCounting.Short
