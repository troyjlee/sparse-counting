import SparseCounting.WideBound
import SparseCounting.WideBudget

/-!
# Uniform budgets for a fixed number of recursion levels

All dimensions here are natural numbers. A single polylogarithmic
allowance covers the order, the gate cost, the loss in the number
of copies, and the scale exponent on both branches.
-/

noncomputable section
namespace SparseCounting.Wide.Window.Padding

variable {M u q n m D k P R S I H l v ρ e : ℕ}

/-- Both prime powers can be chosen in the same short range. -/
def InRange (M u q : ℕ) := M^(2*u+2) < q ∧ q ≤ (M+1)^(2*u+4)

theorem order_range (hM : 1 < M) {p : ℕ} (hp : 1 < p) (hp' : p ≤ 3) (u : ℕ) :
    InRange M u (Cyclo.order p (M^(2*u+2))) := by
  have hpow : 0 < M^(2*u+2) := pow_pos (by omega) _
  refine ⟨Cyclo.order_gt hp _, (Cyclo.order_le_mul p hpow).trans ?_⟩
  have hl : p ≤ (M+1)^2 := by
    exact hp'.trans ((by decide : 3 ≤ 3^2).trans (Nat.pow_le_pow_left (by omega) 2))
  rw [show 2*u+4 = 2+(2*u+2) by omega,pow_add (M+1) 2 (2*u+2)]
  exact Nat.mul_le_mul hl (Nat.pow_le_pow_left (by omega) _)

def factor (D k : ℕ) := Short.Circuit.constant*(D+1)^5 + 2*k + 1
def degree (D P R u : ℕ) := 5 + D + 2*P + 2*R + 2*(2*u+4)
def budget (D k P R u n : ℕ) := factor D k * (Nat.clog 2 n+1)^degree D P R u

theorem budget_pow (D k P R u n : ℕ) :
    (budget D k P R u n)^(k+3) =
      (factor D k)^(k+3) * (Nat.clog 2 n+1)^(degree D P R u*(k+3)) := by
  rw [budget,mul_pow,pow_mul]

theorem core_le (D k P R u n : ℕ) :
    (Nat.clog 2 n+1)^degree D P R u ≤ budget D k P R u n :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem power_le {z : ℕ} (hM : M+1 ≤ (Nat.clog 2 n+1)^2) (hz : 2*z ≤ degree D P R u) :
    (M+1)^z ≤ (Nat.clog 2 n+1)^degree D P R u := by
  refine (Nat.pow_le_pow_left hM z).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) hz

theorem order_budget (hM : M+1 ≤ (Nat.clog 2 n+1)^2) (hq : InRange M u q)
    (D k P R : ℕ) : q ≤ (budget D k P R u n)^(k+3) := by
  exact ((hq.2.trans (power_le hM (by unfold degree; omega))).trans
    (core_le D k P R u n)).trans (Nat.le_self_pow (by omega) _)

/-- The padded side bound already controls the logarithm of the base side. -/
theorem base_log (hS : S ≤ n*(Nat.clog 2 n+1)^D) :
    Nat.clog 2 S + 1 ≤ (D+1)*(Nat.clog 2 n+1) := by
  let L := Nat.clog 2 n
  have hL : L+1 ≤ 2^L := Nat.lt_two_pow_self
  have hb : S ≤ 2^(L+L*D) := by
    rw [pow_add,pow_mul]
    exact hS.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.pow_le_pow_left hL D))
  have hs := Nat.clog_le_of_le_pow hb
  change Nat.clog 2 S + 1 ≤ (D+1)*(L+1)
  rw [Nat.add_mul,Nat.mul_add D,Nat.mul_one,one_mul,Nat.mul_comm D L]
  omega

theorem layer_budget (hM : M+1 ≤ (Nat.clog 2 n+1)^2)
    (hS : S ≤ n*(Nat.clog 2 n+1)^D) (k P R u : ℕ) :
    baseGates S + 2*k*(M+1)^P ≤ budget D k P R u n := by
  have h1 := Nat.pow_le_pow_left (base_log hS) 5
  rw [mul_pow] at h1
  have h2 := Nat.pow_le_pow_right (Nat.succ_pos (Nat.clog 2 n))
    (show 5 ≤ degree D P R u by unfold degree; omega)
  have h3 := h1.trans (Nat.mul_le_mul_left _ h2)
  have h4 := power_le hM (show 2*P ≤ degree D P R u by unfold degree; omega)
  unfold budget factor baseGates
  rw [add_mul,add_mul,mul_assoc Short.Circuit.constant]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ h3)
    (Nat.mul_le_mul_left _ h4)).trans (Nat.le_add_right _ _)

theorem to_run
    (hl : Layer (Cyclo.source q (inputs n m)) (H*H) S I l v ρ ((M+1)^P)
      ((q : Cyclo.Ext (Free n m) q)^e))
    (he : e ≤ (M+1)^P) (hρ : l^2 ≤ ρ) (hρ' : ρ ≤ l^2*(M+1)^R)
    (hH : 0 < H) (hl' : 0 < l) (hS : 0 < S) (hI : I^8 ≤ S)
    (hM : M+1 ≤ (Nat.clog 2 n+1)^2)
    (hn : n ≤ H*(S*l^k)) (hm : m ≤ I*v^k)
    (hn' : H*(S*l^k) ≤ n*(Nat.clog 2 n+1)^D) (u : ℕ) :
    Run n m ((budget D k P R u n)^(k+3)) q := by
  have hside : S ≤ n*(Nat.clog 2 n+1)^D :=
    (Nat.le_mul_of_pos_right _ (pow_pos hl' k)).trans
      ((Nat.le_mul_of_pos_left _ hH).trans hn')
  have hcore := core_le D k P R u n
  refine Layer.toRun hl hρ ?_ hS hI hn hm ?_ (layer_budget hM hside k P R u) ?_
  · exact hρ'.trans (Nat.mul_le_mul_left _
      ((power_le hM (by unfold degree; omega)).trans hcore))
  · exact hn'.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right
      (Nat.succ_pos _) (by unfold degree; omega)).trans hcore))
  · rw [Nat.mul_comm]
    exact Nat.mul_le_mul (show k ≤ factor D k by unfold factor; omega)
      (he.trans (power_le hM (by unfold degree; omega)))

end SparseCounting.Wide.Window.Padding
