import SparseCounting.WideUniversal
import SparseCounting.WideCycloBezout

/-!
# An explicit bound on the cost of two reductions

This packages the finite estimates used after the tree reduction.
A common bound on the scale exponent, order, and overhead per output
incurs a fourth power in the final circuit over the integers.
-/

namespace SparseCounting.Wide
open Cyclo (order Ext source)
variable {D n m k j e f c₂ c₃ : ℕ}

theorem gate_le (hd : 1 ≤ D) (hq : 2^(k+1) ≤ D) (hr : 3^(j+1) ≤ D)
    (he : e ≤ D) (hf : f ≤ D) (hc : c₂ ≤ n^2*D) (hb : c₃ ≤ n^2*D) :
    gateBound (n^2) c₂ c₃ k e j f ≤ n^2*(13*D^4) := by
  have hk : k+1 ≤ D := (Nat.lt_two_pow_self (n := k+1)).le.trans hq
  have hj : j+1 ≤ D := (Nat.lt_two_pow_self (n := j+1)).le.trans
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans hr)
  have hu : (k+1)*e ≤ D^2 := by rw [sq]; exact Nat.mul_le_mul hk he
  have hv : (j+1)*f ≤ D^2 := by rw [sq]; exact Nat.mul_le_mul hj hf
  have hs : D^3 ≤ D^4 := Nat.pow_le_pow_right hd (by decide)
  have ht : D^2 ≤ D^4 := Nat.pow_le_pow_right hd (by decide)
  have ho : 1 ≤ D^4 := Nat.one_le_pow 4 _ hd
  unfold gateBound
  refine (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul hc (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_left hq 2))) le_rfl)
    (Nat.add_le_add (Nat.mul_le_mul hb (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_left hr 2))) le_rfl))
    (Nat.mul_le_mul_left (n^2) (Nat.mul_le_mul (Nat.add_le_add (le_refl 2)
      (Nat.mul_le_mul_left 3 hu)) hv))).trans ?_
  calc
    _ = n^2 * (4*D^3+4+2*D^2+3*D^4) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem Universal.budget (hd : 1 ≤ D) (hq : 2^(k+1) ≤ D) (hr : 3^(j+1) ≤ D)
    (he : e ≤ D) (hf : f ≤ D) (hc : c₂ ≤ n^2*D) (hb : c₃ ≤ n^2*D)
    (h₂ : Scaled (inputs n m) (out n m) (2^(k+1)) e c₂)
    (h₃ : Scaled (inputs n m) (out n m) (3^(j+1)) f c₃) :
    Universal n m (n^2*(13*D^4)) :=
  (Universal.from_two h₂ h₃).weaken (gate_le hd hq hr he hf hc hb)

def Run (n m D q : ℕ) :=
  ∃ e ≤ D, ∃ c ≤ n^2*D, Scaled (inputs n m) (out n m) q e c

theorem Run.widen {q : ℕ} (h : Run n m D q) {F : ℕ} (hd : D ≤ F) :
    Run n m F q := by
  obtain ⟨e,he,c,hc,h⟩ := h
  exact ⟨e,he.trans hd,c,hc.trans (Nat.mul_le_mul_left _ hd),h⟩

theorem Run.finish {N : ℕ} (hd : 1 ≤ D) (hq : order 2 N ≤ D) (hr : order 3 N ≤ D)
    (h₂ : Run n m D (order 2 N)) (h₃ : Run n m D (order 3 N)) :
    Universal n m (n^2*(13*D^4)) := by
  obtain ⟨e,he,c,hc,h₂⟩ := h₂
  obtain ⟨f,hf,b,hb,h₃⟩ := h₃
  exact Universal.budget hd hq hr he hf hc hb h₂ h₃

theorem run_cost {H a ρ u P : ℕ} (hr : ρ ≤ u^2*D) (hn : H*(a*u^k) ≤ n*D)
    (hp : P ≤ D) : H*H*ρ^k*a^2*P ≤ n^2*D^(k+3) := by
  refine (output_cost hr k a P).trans ?_
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left hn 2)
    (Nat.mul_le_mul_left (D^k) hp)).trans_eq ?_
  rw [pow_add]; ring

/-- It suffices to certify one step, its dimensions, and its overhead.
All base cases, recursive calls, grids and padding are included. -/
theorem Layer.toRun {H a b ρ u v P q : ℕ}
    (hl : Layer (source q (inputs n m)) (H*H) a b u v ρ P ((q : Ext (Free n m) q)^e))
    (hu : u^2 ≤ ρ) (hr : ρ ≤ u^2*D)
    (ha : 0 < a) (hb : b^8 ≤ a) (hn : n ≤ H*(a*u^k)) (hm : m ≤ b*v^k)
    (hn' : H*(a*u^k) ≤ n*D) (hp : baseGates a+2*k*P ≤ D)
    (he : e*k ≤ D) : Run n m (D^(k+3)) q :=
  ⟨_,he.trans (Nat.le_self_pow (by omega) D),_,run_cost hr hn' hp,
    scaled_run hl hu ha hb hn hm⟩

end SparseCounting.Wide
