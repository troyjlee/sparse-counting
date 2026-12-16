import SparseCounting.Radii
import SparseCounting.FiniteLaw

/-!
# Generating finite coins with fair bits

One attempt reads a binary block and retries if the value is outside
the range. The geometric sums count the mass of each accepted outcome
and the expected number of blocks read, including the final block.
-/

noncomputable section
open Finset
namespace SparseCounting.Expansion

def binary : (b : ℕ) → Bits b ≃ Fin (2^b)
  | 0 => Equiv.ofUnique _ (Fin 1)
  | b+1 => (Fin.succFunEquiv Bool b).trans
    (((binary b).prodCongr finTwoEquiv.symm).trans
      (finProdFinEquiv.trans (finCongr (pow_succ 2 b).symm)))

def rangeSize (q : ℕ) := 2 ^ Nat.clog 2 q

def miss (q : ℕ) : ℝ := 1 - q / (rangeSize q : ℝ)

theorem block_law (q : ℕ) :
    let number := binary (Nat.clog 2 q)
    chance (fun w ↦ q ≤ (number w).val) = miss q ∧
    ∀ i : Fin q, chance (fun w ↦ (number w).val = i.val) = (rangeSize q : ℝ)⁻¹ := by
  classical
  intro number
  have hq : q ≤ rangeSize q := Nat.le_pow_clog (by decide) q
  have all (f : Fin (rangeSize q) → Prop) :
      chance (fun w ↦ f (number w)) =
        (∑ i : Fin (rangeSize q), flag (f i)) / rangeSize q := by
    unfold chance avg
    rw [number.sum_comp (fun i ↦ flag (f i)), Fintype.card_congr number, Fintype.card_fin]
    rfl
  constructor
  · rw [all (fun i ↦ q ≤ i.val)]
    have a : ∑ i : Fin (rangeSize q), flag (i.val < q) = (q : ℝ) := by
      have e : #{i : Fin (rangeSize q) | i.val < q} = q := by
        refine Eq.trans ?_ (card_range q)
        exact card_bij (fun i _ ↦ i.val) (by simp) (fun _ _ _ _ h ↦ Fin.ext h)
          (fun i hi ↦ ⟨⟨i,(mem_range.mp hi).trans_le hq⟩, by simpa using hi,rfl⟩)
      exact (sum_congr rfl fun i _ ↦ show flag (i.val < q) = (if i.val < q then (1:ℝ) else 0)
        from by by_cases h : i.val < q <;> simp [flag,h]).trans
          ((sum_boole (fun i : Fin (rangeSize q) ↦ i.val < q) univ).trans
            (congrArg (Nat.cast : ℕ → ℝ) e))
    have e : (∑ i : Fin (rangeSize q), flag (q ≤ i.val)) + q = (rangeSize q : ℝ) := by
      rw [← a, ← sum_add_distrib]
      have h (i : Fin (rangeSize q)) : flag (q ≤ i.val) + flag (i.val < q) = 1 := by
        by_cases hi : q ≤ i.val <;> simp [flag,hi,← not_le]
      simp [h]
    have hb : (0 : ℝ) < rangeSize q := by unfold rangeSize; positivity
    unfold miss
    rw [eq_sub_of_add_eq e, sub_div, div_self hb.ne']
  · intro i
    rw [all (fun j ↦ j.val = i.val)]
    let t : Fin (rangeSize q) := ⟨i.val, i.isLt.trans_le hq⟩
    rw [sum_eq_single_of_mem t (mem_univ _)]
    · simp [t, flag]
    · exact fun j _ hj ↦ flag_false (fun e ↦ hj (Fin.ext e))

theorem miss_bounds {q : ℕ} (h : 0 < q) : 0 ≤ miss q ∧ miss q ≤ 1/2 := by
  have hq : q ≤ rangeSize q := Nat.le_pow_clog (by decide) q
  have hb : rangeSize q ≤ 2*q := by
    by_cases he : q = 1
    · simp [he, rangeSize]
    · exact (root_padding (by omega)).le
  have hp : (0 : ℝ) < rangeSize q := by exact_mod_cast h.trans_le hq
  unfold miss
  constructor
  · rw [sub_nonneg, div_le_iff₀ hp, one_mul]
    exact_mod_cast hq
  · have hc : (1:ℝ)/2 ≤ q / (rangeSize q : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hp, one_mul, mul_comm]
      exact_mod_cast hb
    linarith

def retry (q : ℕ) := chance (fun w ↦ q ≤ (binary (Nat.clog 2 q) w).val)
def hit {q : ℕ} (i : Fin q) := chance (fun w ↦ (binary (Nat.clog 2 q) w).val = i.val)

/-- The probability of reaching the block after t failures is retry^t. -/
def attempts (q : ℕ) := ∑' t : ℕ, retry q ^ t

theorem rejection {q : ℕ} (h : 0 < q) :
    (∀ i : Fin q, (∑' t : ℕ, retry q ^ t * hit i) = (q : ℝ)⁻¹) ∧
    attempts q ≤ 2 := by
  obtain ⟨hl,hu⟩ := miss_bounds h
  have h1 : miss q < 1 := by linarith
  have hp : (0:ℝ) < rangeSize q := by unfold rangeSize; positivity
  have hf : retry q = miss q := (block_law q).1
  constructor
  · intro i
    have hi : hit i = (rangeSize q : ℝ)⁻¹ := (block_law q).2 i
    rw [tsum_mul_right, hi, hf, tsum_geometric_of_lt_one hl h1, miss, sub_sub_cancel, inv_div, div_eq_mul_inv]
    field_simp
  · rw [attempts, hf, tsum_geometric_of_lt_one hl h1, inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith

/-- Independent products and explicit recodings of uniform draws.
The recoding charge is supplied by the permutation and tuple routines. -/
inductive Source : Type → Type 1 where
  | unit : Source Unit
  | roll (q : ℕ) (hq : 0 < q) : Source (Fin q)
  | pair {X Y : Type} [Fintype X] [Fintype Y] (a : Source X) (b : Source Y) : Source (X × Y)
  | rename {X Y : Type} [Fintype X] (a : Source X) (e : X ≃ Y) (cost : ℕ) : Source Y

namespace Source

variable {Ω : Type}

def probability : {X : Type} → Source X → X → ℝ
  | _, unit, _ => 1
  | _, roll q _, i => ∑' t : ℕ, retry q ^ t * hit i
  | _, pair s t, x => s.probability x.1 * t.probability x.2
  | _, rename s e _, y => s.probability (e.symm y)

def expected : {X : Type} → Source X → ℝ
  | _, unit => 0
  | _, roll q _ => attempts q * (Nat.clog 2 q + (1:ℝ))
  | _, pair s t => s.expected + t.expected
  | _, rename s _ c => s.expected + c

def charge : {X : Type} → Source X → ℕ
  | _, unit => 0
  | _, roll q _ => 2 * (Nat.clog 2 q + 1)
  | _, pair s t => s.charge + t.charge
  | _, rename s _ c => s.charge + c

theorem uniform (s : Source Ω) : ∀ [Fintype Ω] (x : Ω),
    s.probability x = (Fintype.card Ω : ℝ)⁻¹ := by
  induction s with
  | unit =>
    intro fi x
    rw [probability, Fintype.card_unique]; simp
  | roll q h =>
    intro fi x
    have ef : fi = Fin.fintype q := Subsingleton.elim _ _
    subst fi
    simpa [probability] using (rejection h).1 x
  | @pair X Y f g s t ih jt =>
    intro fi x
    have ef : fi = @instFintypeProd X Y f g := Subsingleton.elim _ _
    subst fi
    rw [probability, ih, jt, Fintype.card_prod, Nat.cast_mul, mul_inv]
  | rename s e c ih =>
    intro fi x
    rw [probability, ih, Fintype.card_congr e]

theorem expected_le (s : Source Ω) : s.expected ≤ s.charge := by
  induction s with
  | unit => simp [expected, charge]
  | roll q h =>
    simp only [expected, charge, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (rejection h).2 (by positivity)
  | pair s t ih jt => rw [expected, charge, Nat.cast_add]; exact add_le_add ih jt
  | rename s e c ih => rw [expected, charge, Nat.cast_add]; gcongr

def tuple (q : ℕ) (hq : 0 < q) : (m : ℕ) → Source (Fin m → Fin q)
  | 0 => rename unit (Equiv.ofUnique _ _) 0
  | m+1 => rename (pair (tuple q hq m) (roll q hq)) (Fin.succFunEquiv _ m).symm (m+1)

def permutation : (n : ℕ) → Source (Equiv.Perm (Fin n))
  | 0 => rename unit (Equiv.ofUnique _ _) 0
  | n+1 => rename (pair (roll (n+1) (Nat.succ_pos _)) (permutation n))
    Equiv.Perm.decomposeFin.symm (n+1)

theorem tuple_charge {q m n : ℕ} (h : 0 < q) (hq : q ≤ n) (hm : m ≤ n) :
    (tuple q h m).charge ≤ m * (3*n+2) := by
  induction m with
  | zero => simp [tuple, charge]
  | succ m ih =>
    have hc : Nat.clog 2 q ≤ n :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr (hq.trans Nat.lt_two_pow_self.le)
    rw [tuple, charge, charge, charge, Nat.succ_mul m]
    have := ih (by omega)
    omega

theorem permutation_charge (n : ℕ) : (permutation n).charge ≤ n * (3*n+2) := by
  induction n with
  | zero => simp [permutation, charge]
  | succ n ih =>
    have hc : Nat.clog 2 (n+1) ≤ n+1 :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
    rw [permutation, charge, charge, charge, Nat.succ_mul]
    nlinarith

end Source
end SparseCounting.Expansion
