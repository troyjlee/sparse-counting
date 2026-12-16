import SparseCounting.WideTypeRound

/-!
# Integral side, width, and number of copies after symmetrizing

All floors and ceilings are on positive integers at admissible lengths.
The copy count for the layer depends on the auxiliary order q. The target
dimensions and the scale exponent of the tree do not depend on q.
-/

noncomputable section
open Finset Real
namespace SparseCounting.Wide.Window.Tree

variable {s : Shape} (t : Tree s)

def lam (M u : ℕ) := t.F M u / t.E M
def mu (M u : ℕ) := min (t.lam M u) (t.J M u / t.I M)
def S (M : ℕ) := t.E M * Round.up (max (2^M) (t.I M ^ 8)) (t.E M)

def side (M u k : ℕ) := t.H M * (t.S M * t.lam M u ^ k)
def width (M u k : ℕ) := t.I M * t.mu M u ^ k

def L (M u q : ℕ) := t.Q M u * q^(2 * Fintype.card t.Node)
def rho (M u q : ℕ) := Round.up (t.L M u q ^ 2) (t.H M ^ 2)
def rhoExponent (u : ℕ) :=
  (1 + t.error u + (2*u+4) * (2 * Fintype.card t.Node)) * 2
def e1 (M u : ℕ) := M + (∑ j : t.Node, t.digits M u j) + 2 * Fintype.card t.Node

/-- Exactly the lower bounds needed for the two integer ratios. -/
structure Admissible (M u : ℕ) : Prop extends t.Valid M u where
  hE : t.E M ≤ t.F M u
  hI : t.I M ≤ t.J M u

theorem S_bounds (M : ℕ) :
    max (max (2^M) (t.I M ^ 8)) (t.E M) ≤ t.S M ∧
    t.S M ≤ 2 * max (max (2^M) (t.I M ^ 8)) (t.E M) :=
  Round.mul_up_max ((pow_pos (by decide : 0 < 2) M).trans_le (le_max_left _ _)) (t.E_pos _)

theorem two_pow_le_S (M : ℕ) : 2^M ≤ t.S M :=
  (le_max_left _ _).trans ((le_max_left _ _).trans (t.S_bounds M).1)

theorem S_pos (M : ℕ) : 0 < t.S M :=
  (pow_pos (by decide : 0 < 2) M).trans_le (t.two_pow_le_S M)

theorem I_pow_le_S (M : ℕ) : t.I M ^ 8 ≤ t.S M :=
  (le_max_right _ _).trans ((le_max_left _ _).trans (t.S_bounds M).1)

theorem E_dvd_S (M : ℕ) : t.E M ∣ t.S M := dvd_mul_right _ _

theorem E_lam_le (M u : ℕ) : t.E M * t.lam M u ≤ t.F M u := Nat.mul_div_le _ _

theorem mu_le (M u : ℕ) : t.mu M u ≤ t.lam M u := min_le_left _ _

theorem I_mu_le (M u : ℕ) : t.I M * t.mu M u ≤ t.J M u :=
  (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)

variable {t} {M u q : ℕ}

namespace Valid

variable (g : t.Valid M u)
include g

theorem e1_le : t.e1 M u ≤ (1 + Fintype.card t.Node * 3) * M := by
  have hsum := sum_le_card_nsmul univ (fun j ↦ t.digits M u j) M (fun j _ ↦ g.digits_le j)
  rw [card_univ, smul_eq_mul] at hsum
  have h := Nat.le_mul_of_pos_right (Fintype.card t.Node) (Nat.zero_lt_one.trans g.hM)
  unfold e1
  rw [add_mul, one_mul, mul_assoc, mul_left_comm _ 3]
  omega

theorem L_sq_le : t.L M u q ^ 2 ≤ t.H M ^ 2 * t.rho M u q :=
  Round.le_mul_up _ (pow_pos g.H_pos 2)

end Valid

namespace Admissible

variable (g : t.Admissible M u)
include g

theorem lam_pos : 0 < t.lam M u := Nat.div_pos g.hE (t.E_pos _)
theorem mu_pos : 0 < t.mu M u := lt_min g.lam_pos (Nat.div_pos g.hI (t.I_pos _))

theorem side_pos (k : ℕ) : 0 < t.side M u k :=
  Nat.mul_pos g.H_pos (Nat.mul_pos (t.S_pos M) (pow_pos g.lam_pos k))

theorem width_pos (k : ℕ) : 0 < t.width M u k :=
  Nat.mul_pos (t.I_pos M) (pow_pos g.mu_pos k)

private theorem Q_bounds :
    t.H M * t.lam M u ≤ t.Q M u ∧
    t.Q M u ≤ t.H M * t.lam M u * (2 * (M+1)^(t.error u)) := by
  obtain ⟨hl, hu⟩ := g.area_bounds
  constructor
  · refine Nat.le_of_mul_le_mul_right ?_ (t.E_pos M)
    rw [mul_assoc, mul_comm (t.lam M u)]
    exact (Nat.mul_le_mul_left _ (t.E_lam_le M u)).trans hl
  · refine Nat.le_of_mul_le_mul_right ?_ (t.E_pos M)
    refine hu.trans ?_
    have h := (Round.div_bounds (t.E_pos M) g.hE).2
    change t.F M u ≤ 2 * (t.E M * t.lam M u) at h
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)).trans_eq (by ring)

private theorem L_bounds (hq : 0 < q) (hqp : q ≤ (M+1)^(2*u+4)) :
    t.H M * t.lam M u ≤ t.L M u q ∧
    t.L M u q ≤ t.H M * t.lam M u *
      (M+1)^(1 + t.error u + (2*u+4) * (2 * Fintype.card t.Node)) := by
  obtain ⟨hl, hu⟩ := g.Q_bounds
  refine ⟨hl.trans (Nat.le_mul_of_pos_right _ (pow_pos hq _)), ?_⟩
  rw [pow_add, pow_add, pow_one, pow_mul, ← mul_assoc]
  have h₂ : 2 ≤ M+1 := Nat.succ_le_succ g.hM.le
  exact Nat.mul_le_mul (hu.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ h₂))) (Nat.pow_le_pow_left hqp _)

/-- Sharp lower bound and an explicit polynomial overhead for replication. -/
theorem rho_bounds (hq : 0 < q) (hqp : q ≤ (M+1)^(2*u+4)) :
    t.lam M u ^ 2 ≤ t.rho M u q ∧
    t.rho M u q ≤ t.lam M u ^ 2 * (M+1)^t.rhoExponent u := by
  obtain ⟨hl, hu⟩ := g.L_bounds hq hqp
  constructor
  · refine Nat.le_of_mul_le_mul_left ?_ (pow_pos g.H_pos 2)
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left hl _).trans g.L_sq_le
  · rw [rho, Round.up_le (pow_pos g.H_pos _), rhoExponent, pow_mul (M+1) _ 2,
      ← mul_assoc, ← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hu _

end Admissible
end SparseCounting.Wide.Window.Tree
