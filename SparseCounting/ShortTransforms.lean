import SparseCounting.ShortGates

/-!
# Arithmetic circuits for coefficient transforms

First build the recursive tables for all first input digits. Their
signals can be read by every output word and coefficient. This is
the sharing responsible for the factor 25^m in the gate count.
-/

noncomputable section
open Finset
namespace SparseCounting.Short.Circuit

variable {X R : Type*} {d n : ℕ} {S : Set (X → R)}

def signals {ι : Type} (f : X → ι → Front R d) : Set (X → R) :=
  Set.range (fun p : ι × Fin (d+1) ↦ fun x ↦ f x p.1 p.2)

theorem in_signals {ι : Type} (f : X → ι → Front R d) (i : ι) (t : Fin (d+1)) :
    (fun x ↦ f x i t) ∈ signals f := ⟨(i,t),rfl⟩

def perOp (d : ℕ) := 2*(d+1)^2

variable [CommRing R]

theorem build_signals {ι : Type} [Fintype ι] (f : X → ι → Front R d)
    (h : ∀ i t, Builds S {fun x ↦ f x i t} n) :
    Builds S (signals f) (Fintype.card ι * (d+1) * n) := by
  have he : Fintype.card (ι × Fin (d+1)) = Fintype.card ι * (d+1) := by simp
  rw [← he]
  exact Builds.table (fun p : ι × Fin (d+1) ↦ fun x ↦ f x p.1 p.2) fun p ↦ h p.1 p.2

variable {α β : Type} [Fintype α] [Fintype β]

theorem transform (W : β → α → Polynomial R) (f : X → Word n α → Front R d)
    (hf : ∀ i t, Ready S (fun x ↦ f x i t)) :
    Builds S (signals (fun x ↦ mapCoeffs W d n (f x)))
      (operations (Fintype.card α) (Fintype.card β) n * perOp d) := by
  induction n with
  | zero =>
    apply Builds.wire
    rintro _ ⟨⟨i,t⟩,rfl⟩
    exact hf Fin.elim0 t
  | succ n ih =>
    let tab (a : α) (x : X) := mapCoeffs W d n (fun i ↦ f x (Fin.cons a i))
    let T (a) := signals (tab a)
    have ht : Builds S (⋃ a, T a)
        (Fintype.card α * (operations (Fintype.card α) (Fintype.card β) n * perOp d)) :=
      Builds.batch T fun a ↦ ih (fun x i ↦ f x (Fin.cons a i)) (fun _ t ↦ hf _ t)
    have hw (z : Word (n+1) β) (t : Fin (d+1)) :
        Builds (⋃ a, T a) {fun x ↦ mapCoeffs W d (n+1) (f x) z t}
          (Fintype.card α * (2*(d+1)+1)) := by
      simp only [mapCoeffs, Finset.sum_apply]
      let y : Word n β := fun i ↦ z i.succ
      refine Builds.sum (fun a x ↦ convolution (takeCoeffs d (W (z 0) a)) (tab a x y) t) ?_
      intro a
      apply convolution_gate (a := fun _ ↦ takeCoeffs d (W (z 0) a)) (b := fun x ↦ tab a x y)
      · exact fun _ ↦ Ready.const _
      · exact fun u ↦ Or.inl (Set.mem_iUnion.mpr ⟨a,in_signals (tab a) y u⟩)
    rw [operations,add_mul,mul_assoc (Fintype.card α)]
    refine ht.chain ((build_signals (fun x ↦ mapCoeffs W d (n+1) (f x)) hw).weaken ?_)
    rw [Fintype.card_fun,Fintype.card_fin]
    calc
      _ ≤ Fintype.card β ^ (n+1) * (d+1) * (Fintype.card α * (4*(d+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by unfold perOp; ring

end SparseCounting.Short.Circuit
