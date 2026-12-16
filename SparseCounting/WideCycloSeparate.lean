import SparseCounting.WideCycloPhase

/-!
# Exact scaled separation of copies

A grid of (B+T−1)^κ products realizes the κ-fold convolution tensor.
The output at b+k is a coordinate of that tensor. Combining the grid
with q choices of a single common parameter isolates i=b and j=k.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Cyclo

variable {κ B T m a q : ℕ}
variable (R : Type*) [CommRing R]

/-- Evaluation on a grid, defined as a product of one-coordinate maps. -/
def weight (q : ℕ) (u : Fin κ → Fin m) (i : Fin κ → Fin a) : Ext R q :=
  ∏ r, (zeta R q^(u r).val)^(i r).val

/-- Output interpolation at the coordinatewise sum b+k. -/
def decoder (q : ℕ) (u : Fin κ → Fin m) (b : Fin κ → Fin B)
    (k : Fin κ → Fin T) : Ext R q :=
  ∏ r, (basis q m (zeta R q) (u r).val).coeff ((b r).val + (k r).val)

/-- The exact κ-digit convolution tensor. -/
theorem grid (hq : B + T - 1 ≤ q) (i b : Fin κ → Fin B) (j k : Fin κ → Fin T) :
    ∑ u : Fin κ → Fin (B + T - 1), weight R q u i * weight R q u j * decoder R q u b k =
      if supported i b j k then (q : Ext R q)^κ else 0 := by
  unfold weight decoder
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun r (t : Fin (B + T - 1)) ↦
    (zeta R q^t.val)^(i r).val * (zeta R q^t.val)^(j r).val *
      (basis q (B + T - 1) (zeta R q) t.val).coeff ((b r).val + (k r).val))]
  simp_rw [tensor_fin R hq]
  by_cases h : supported i b j k
  · rw [ite_eq_left h]
    unfold supported at h
    simp [h]
  · rw [ite_eq_right h]
    obtain ⟨r, hr⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ r) (ite_eq_right hr)

/-- Source index for all products. -/
abbrev Source (q κ B T : ℕ) := Fin q × (Fin κ → Fin (B + T - 1))

theorem source_card (q κ B T : ℕ) :
    Fintype.card (Source q κ B T) = q * (B + T - 1)^κ := by
  simp [Source]

/-- Shared leg at the input label i. It is independent of b. -/
def shared (t : Fin q) (u : Fin κ → Fin m) (i : Fin κ → Fin B) : Ext R q :=
  (zeta R q^t.val)^sharedExp i * weight R q u i

/-- First unshared leg at the label b and inner coordinate j. -/
def second (t : Fin q) (u : Fin κ → Fin m) (b : Fin κ → Fin B)
    (j : Fin κ → Fin T) : Ext R q :=
  (zeta R q^t.val)^secondExp b j * weight R q u j

/-- Second unshared leg at the label b and inner coordinate k. -/
def third (t : Fin q) (u : Fin κ → Fin m) (b : Fin κ → Fin B)
    (k : Fin κ → Fin T) : Ext R q :=
  ((zeta R q^t.val)^(q-1))^thirdExp b k * decoder R q u b k

/-- Isolation with exactly q(B+T−1)^κ products. -/
theorem separate (hq : B + T - 1 ≤ q) (hdeg : κ * (B-1)^2 < q)
    (i b : Fin κ → Fin B) (j k : Fin κ → Fin T) :
    ∑ s : Source q κ B T, shared R s.1 s.2 i * second R s.1 s.2 b j * third R s.1 s.2 b k =
      if i = b ∧ j = k then (q : Ext R q)^(κ+1) else 0 := by
  rw [Fintype.sum_prod_type]
  trans ∑ t : Fin q,
    ((zeta R q^t.val)^sharedExp i * (zeta R q^t.val)^secondExp b j *
      ((zeta R q^t.val)^(q-1))^thirdExp b k) *
    (if supported i b j k then (q : Ext R q)^κ else 0)
  · refine sum_congr rfl fun t _ ↦ ?_
    rw [← grid R hq, mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    unfold shared second third
    ring
  rw [← sum_mul]
  by_cases h : supported i b j k
  · rw [ite_eq_left h, phase_sum R hdeg h]
    by_cases he : i = b
    · subst i
      have hjk : j = k := funext fun r ↦ Fin.ext (Nat.add_left_cancel (h r)).symm
      simp [hjk, pow_succ']
    · simp [he]
  · have hn : ¬ (i = b ∧ j = k) := by
      rintro ⟨rfl, rfl⟩
      exact h fun _ ↦ rfl
    simp [h, hn]

/-- Any injection into the box gives exactly h independent labels. -/
theorem separate_labels {ι : Type*} [DecidableEq ι] (label : ι ↪ (Fin κ → Fin B))
    (hq : B + T - 1 ≤ q) (hdeg : κ * (B-1)^2 < q) (i b : ι) (j k : Fin κ → Fin T) :
    ∑ s : Source q κ B T, shared R s.1 s.2 (label i) * second R s.1 s.2 (label b) j *
        third R s.1 s.2 (label b) k =
      if i = b ∧ j = k then (q : Ext R q)^(κ+1) else 0 := by
  rw [separate R hq hdeg]
  simp

/-- Canonical labelling by the smallest uniform digit box. In particular
h = 1 uses the unique empty digit vector. -/
def labels (h : ℕ) (hB : 1 < B) : Fin h ↪ (Fin (Nat.clog B h) → Fin B) :=
  (Fin.castLEEmb (Nat.le_pow_clog hB h)).trans finFunctionFinEquiv.symm.toEmbedding

theorem leg_sizes (h : ℕ) (hB : 1 < B) (hT : 0 < T) :
    h ≤ (B + T - 1) ^ Nat.clog B h ∧
    T ^ Nat.clog B h ≤ (B + T - 1) ^ Nat.clog B h := by
  exact ⟨(Nat.le_pow_clog hB h).trans (Nat.pow_le_pow_left (by omega) _),
    Nat.pow_le_pow_left (by omega) _⟩

/-- An h-way copy isolation identity with no extra label assumptions. -/
theorem separate_h {h : ℕ} (hB : 1 < B) (hq : B + T - 1 ≤ q)
    (hdeg : Nat.clog B h * (B-1)^2 < q) (i b : Fin h)
    (j k : Fin (Nat.clog B h) → Fin T) :
    ∑ s : Source q (Nat.clog B h) B T,
        shared R s.1 s.2 (labels h hB i) * second R s.1 s.2 (labels h hB b) j *
          third R s.1 s.2 (labels h hB b) k =
      if i = b ∧ j = k then (q : Ext R q)^(Nat.clog B h+1) else 0 :=
  separate_labels R (labels h hB) hq hdeg i b j k

end SparseCounting.Wide.Cyclo
