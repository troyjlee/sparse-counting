import SparseCounting.WideSigns
import SparseCounting.ShortRingCircuit

/-!
# Base case in the integer circuit model

Here each signal is itself a ring element. The base algorithm can
therefore be applied to blocks of signals inside a larger circuit,
including a circuit in a cyclotomic quotient of a polynomial ring.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Base
open Short
variable {R : Type*} [CommRing R] {d n m : ℕ} {S : Set R}

theorem convolution_gate {a b : Front R d} (ha : ∀ t, Ready S (a t))
    (hb : ∀ t, Ready S (b t)) (t : Fin (d+1)) :
    Builds S {convolution (a) (b) t} (2 * (d+1)) := by
  unfold convolution
  refine (Builds.sum (n := 1) (fun i : Fin (t.val+1) ↦
    a ⟨i.val, by omega⟩ * b ⟨t.val-i.val, by omega⟩)
    (fun _ ↦ Builds.mul (ha _) (hb _))).weaken ?_
  rw [Fintype.card_fin]
  omega

def signals {ι : Type} (f : ι → Front R d) : Set R :=
  Set.range (fun p : ι × Fin (d+1) ↦ f p.1 p.2)

omit [CommRing R] in
theorem in_signals {ι : Type} (f : ι → Front R d) (i : ι) (t : Fin (d+1)) :
    (f i t) ∈ signals f := ⟨(i,t),rfl⟩

open Short.Circuit (perOp)

theorem build_signals {ι : Type} [Fintype ι] (f : ι → Front R d)
    (h : ∀ i t, Builds S {f i t} n) :
    Builds S (signals f) (Fintype.card ι * (d+1) * n) := by
  have he : Fintype.card (ι × Fin (d+1)) = Fintype.card ι * (d+1) := by simp
  rw [← he]
  exact Builds.table (fun p : ι × Fin (d+1) ↦ f p.1 p.2) fun p ↦ h p.1 p.2

variable {α β : Type} [Fintype α] [Fintype β]

theorem transform (W : β → α → Polynomial R) (f : Word n α → Front R d)
    (hc : ∀ z a, MonoSign (W z a))
    (hf : ∀ i t, Ready S (f i t)) :
    Builds S (signals (mapCoeffs W d n f))
      (operations (Fintype.card α) (Fintype.card β) n * perOp d) := by
  induction n with
  | zero =>
    apply Builds.wire
    rintro _ ⟨⟨i,t⟩,rfl⟩
    exact hf Fin.elim0 t
  | succ n ih =>
    let tab (a : α) := mapCoeffs W d n (fun i ↦ f (Fin.cons a i))
    let T (a) := signals (tab a)
    have ht : Builds S (⋃ a, T a)
        (Fintype.card α * (operations (Fintype.card α) (Fintype.card β) n * perOp d)) :=
      Builds.batch T fun a ↦ ih (fun i ↦ f (Fin.cons a i)) (fun _ t ↦ hf _ t)
    have hw (z : Word (n+1) β) (t : Fin (d+1)) :
        Builds (⋃ a, T a) {mapCoeffs W d (n+1) f z t}
          (Fintype.card α * (2*(d+1)+1)) := by
      simp only [mapCoeffs, Finset.sum_apply]
      let y : Word n β := fun i ↦ z i.succ
      refine Builds.sum (fun a ↦ convolution (takeCoeffs d (W (z 0) a)) (tab a y) t) ?_
      intro a
      apply convolution_gate (a := takeCoeffs d (W (z 0) a)) (b := tab a y)
      · exact fun i ↦ (hc _ _).ready i.val
      · exact fun u ↦ Or.inl (Set.mem_iUnion.mpr ⟨a,in_signals (tab a) y u⟩)
    rw [operations,add_mul,mul_assoc (Fintype.card α)]
    refine ht.chain ((build_signals (mapCoeffs W d (n+1) f) hw).weaken ?_)
    rw [Fintype.card_fun,Fintype.card_fin]
    calc
      _ ≤ Fintype.card β ^ (n+1) * (d+1) * (Fintype.card α * (4*(d+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by unfold perOp; ring

theorem ready_coeff {f : R} (hf : Ready S f) (t : Fin (d+1)) :
    Ready S (takeCoeffs d (Polynomial.C f) t) := by
  by_cases h : t.val = 0
  · simpa only [takeCoeffs,Polynomial.coeff_C,h,↓reduceIte] using hf
  · simp only [takeCoeffs,Polynomial.coeff_C,h,↓reduceIte]
    exact Ready.zero

theorem pointwise (u v : Word m Out → Front R d) :
    Builds (signals u ∪ signals v)
      (signals (fun p ↦ convolution (u p) (v p)))
      ((Fintype.card Out)^m * perOp d) := by
  refine (build_signals _ (n := 2*(d+1)) ?_).weaken ?_
  · intro p t
    apply convolution_gate (a := u p) (b := v p)
    · exact fun j ↦ Or.inl (Or.inl (in_signals u p j))
    · exact fun j ↦ Or.inl (Or.inr (in_signals v p j))
  · rw [Fintype.card_fun,Fintype.card_fin,perOp]
    exact le_of_eq (by ring)

theorem kernel (A B : Buffer R m) (ha : ∀ i, Ready S (A i))
    (hb : ∀ i, Ready S (B i)) :
    Builds S (Set.range (fun z : Word m Out ↦ prefixProduct A B z))
      (arithmetic m * perOp (4*m)) := by
  let d := 4*m
  let u := mapCoeffs (left R) d m (fun a ↦ takeCoeffs d (Polynomial.C (A a)))
  let v := mapCoeffs (right R) d m (fun a ↦ takeCoeffs d (Polynomial.C (B a)))
  let w (p : Word m Out) := convolution (u p) (v p)
  have hu := transform (left R) (fun a ↦ takeCoeffs d (Polynomial.C (A a)))
    (fun _ _ ↦ (signed_U _ _).mul (signed_V _ _)) (fun a t ↦ ready_coeff (ha a) t)
  have hv := transform (right R) (fun a ↦ takeCoeffs d (Polynomial.C (B a)))
    (fun _ _ ↦ (signed_V _ _).mul (signed_U _ _)) (fun a t ↦ ready_coeff (hb a) t)
  have hz := transform (S := signals w) (post R) w
    (fun _ _ ↦ (signed_D _ _).mul (signed_D _ _)) (fun p t ↦ Or.inl (in_signals w p t))
  refine ((((hu.join hv).chain (pointwise u v)).chain hz).read ?_).weaken ?_
  · rintro _ ⟨z,rfl⟩
    exact Or.inl (in_signals (mapCoeffs (post R) d m w) z (Fin.last d))
  · unfold arithmetic d
    exact le_of_eq (by ring)

end SparseCounting.Wide.Base
