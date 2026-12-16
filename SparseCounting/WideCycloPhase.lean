import SparseCounting.WideCycloTransform

/-!
# Isolation by the squared distance between digit vectors

The three phase factors are units raised to natural powers. Only the third
one needs an inverse, implemented by a nonnegative power of the root.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Cyclo

variable {κ B T q : ℕ}

/-- The exponent on the shared leg. -/
def sharedExp (i : Fin κ → Fin B) : ℕ :=
  ∑ r, (i r).val ^ 2

/-- The exponent on the second leg. -/
def secondExp (b : Fin κ → Fin B) (j : Fin κ → Fin T) : ℕ :=
  ∑ r, ((b r).val ^ 2 + 2 * (b r).val * (j r).val)

/-- Magnitude of the negative exponent on the output leg, at v = b + k. -/
def thirdExp (b : Fin κ → Fin B) (k : Fin κ → Fin T) : ℕ :=
  ∑ r, 2 * (b r).val * ((b r).val + (k r).val)

/-- Squared distance in the integer box. -/
def distSq (i b : Fin κ → Fin B) : ℕ :=
  ∑ r, ((i r).val - (b r).val + ((b r).val - (i r).val)) ^ 2

private theorem sq_identity (x y w : ℕ) :
    x^2 + (y^2 + 2*y*w) = (x - y + (y - x))^2 + 2*y*(x+w) := by
  rcases le_total x y with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le (Nat.le_add_right x d), Nat.add_sub_cancel_left]
    ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le (Nat.le_add_right y d), Nat.add_sub_cancel_left]
    ring

/-- The convolution support condition in digit coordinates. -/
def supported (i b : Fin κ → Fin B) (j k : Fin κ → Fin T) : Prop :=
  ∀ r, (b r).val + (k r).val = (i r).val + (j r).val

instance (i b : Fin κ → Fin B) (j k : Fin κ → Fin T) : Decidable (supported i b j k) :=
  inferInstanceAs (Decidable (∀ r, (b r).val + (k r).val = (i r).val + (j r).val))

theorem exp_identity {i b : Fin κ → Fin B} {j k : Fin κ → Fin T} (h : supported i b j k) :
    sharedExp i + secondExp b j = distSq i b + thirdExp b k := by
  unfold sharedExp secondExp thirdExp distSq
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun r _ ↦ by rw [h r, sq_identity]

theorem distSq_bound (i b : Fin κ → Fin B) : distSq i b ≤ κ * (B-1)^2 := by
  calc
    _ ≤ ∑ _ : Fin κ, (B-1)^2 := by
      refine sum_le_sum fun r _ ↦ Nat.pow_le_pow_left ?_ 2
      have hi := (i r).isLt
      have hb := (b r).isLt
      omega
    _ = _ := by simp

theorem distSq_eq_zero (i b : Fin κ → Fin B) : distSq i b = 0 ↔ i = b := by
  constructor
  · intro h
    have h' := (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp h
    funext r
    specialize h' r (mem_univ r)
    apply Fin.ext
    rw [sq, Nat.mul_eq_zero] at h'
    omega
  · rintro rfl
    simp [distSq]

/-- An identity in the arbitrary target ring, requiring no cancellation. -/
theorem phase_identity {A : Type*} [CommRing A] (x : Aˣ) {i b : Fin κ → Fin B}
    {j k : Fin κ → Fin T} (h : supported i b j k) :
    (x : A)^sharedExp i * (x : A)^secondExp b j * (↑x⁻¹ : A)^thirdExp b k =
      (x : A)^distSq i b := by
  rw [← pow_add, exp_identity h, pow_add, mul_assoc, ← mul_pow, x.mul_inv, one_pow, mul_one]

variable (R : Type*) [CommRing R]

/-- Summing the phases over the entire q-grid isolates the diagonal. -/
theorem phase_sum (hq : κ * (B-1)^2 < q) {i b : Fin κ → Fin B}
    {j k : Fin κ → Fin T} (h : supported i b j k) :
    ∑ t : Fin q,
      (zeta R q^t.val)^sharedExp i * (zeta R q^t.val)^secondExp b j *
        ((zeta R q^t.val)^(q-1))^thirdExp b k =
      if i = b then (q : Ext R q) else 0 := by
  have h0 : 0 < q := by omega
  trans ∑ t : Fin q, (zeta R q^t.val)^distSq i b
  · exact sum_congr rfl fun t _ ↦ phase_identity (node R h0 t.val) h
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ (zeta R q^t)^distSq i b)]
  by_cases he : i = b
  · simp [he, distSq]
  · rw [ite_eq_right he]
    exact sum_powers R (Nat.pos_of_ne_zero (mt (distSq_eq_zero i b).mp he))
      ((distSq_bound i b).trans_lt hq)

end SparseCounting.Wide.Cyclo
