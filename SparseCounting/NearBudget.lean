import SparseCounting.NearGrouping
import SparseCounting.NearTape

/-!
# Connecting the expansion algorithm to the search

Within a repetition the compiler is run just once. The bound below
applies to every binary input to the compiler, including wrapped seeds.
-/

noncomputable section
namespace SparseCounting.Nearest
open Expansion

variable {N d g h : ℕ} {c : ℝ}

def width (B : Program 2 d) (u : Bits B.coins.seed) := Fintype.card (Feature (sample B u))

def charge (B : Program 2 d) (u : Bits B.coins.seed) :=
  B.coins.charge + (B.run (B.coins.draw u)).2

def Fits (B : Program 2 d) (h : ℕ) : Prop :=
  ∀ u, (charge B u)^3 ≤ h ∧ (width B u)^8 ≤ h

theorem program_accurate (hd : 0 < d) (hg : 1 < g) : Accurate (program d g) g := by
  intro z
  have he := (integral (p := 2) (by decide : 128 ≤ 4096) hd (precision_bounds hg).1).2.2 z
  have hx : 100 * (g:ℝ) ≤ 2^precision g := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (100*g)
  have hp : 0 ≤ (program d g).error z := by
    rw [Program.error, Program.law _ (fun i ↦ flag (¬((program d g).run i).1.Correct z))]
    exact chance_nonneg _
  exact (mul_le_mul_of_nonneg_right hx hp).trans he

theorem program_size (hd : 0 < d) (hg : 1 < g) (u : Bits (program d g).coins.seed) :
    charge (program d g) u ≤ ceiling d g ∧ width (program d g) u ≤ ceiling d g ^ 2 := by
  let i := (program d g).coins.draw u
  have ha := (precision_bounds hg).1
  have hc := ((build_good (p := 2) (by decide : 128 ≤ 4096) hd ha).1 i).2.2
  obtain ⟨hs,he,_⟩ := (integral (p := 2) (by decide : 128 ≤ 4096) hd ha).1 i
  refine ⟨hc.trans_eq (pow_mul _ _ _).symm, ?_⟩
  rw [sq]
  exact (feature_bound _ he).trans (Nat.mul_le_mul_right _ hs)

theorem program_fits (hn : 2 ≤ N) (hc : 1 ≤ c) (hd : d = ⌈c * Real.logb 2 N⌉₊)
    (hg : 1 < g) (hu : (g:ℝ) ≤ (N:ℝ)^(saving/c)) (hcap : N ≤ g*h) (hh : g ≤ h) :
    Fits (program d g) h := by
  have hs := short_height (ceiling_small hn hc hd hg hu) hcap hh
  intro u
  obtain ⟨he,hw⟩ := program_size (dimensions hn hc hd).1 hg u
  constructor
  · refine (Nat.pow_le_pow_left he 3).trans (le_trans ?_ hs)
    exact Nat.pow_le_pow_right (Nat.two_pow_pos _) (by decide)
  · refine (Nat.pow_le_pow_left hw 8).trans ?_
    rw [← pow_mul]
    exact hs

end SparseCounting.Nearest
