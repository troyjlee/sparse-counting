import SparseCounting.ShortCircuit

/-!
# Combining finite families of circuits

The cost of building independent tables adds. A sum uses at most
one extra addition per summand. These rules produce traces of the
same two primitive operations, even when the tables are shared.
-/

open Finset
namespace SparseCounting.Short.Circuit

variable {X R : Type*} [CommRing R] {S : Set (X → R)} {n : ℕ} {ι : Type*}

theorem Builds.batch [Fintype ι] (T : ι → Set (X → R)) (h : ∀ i, Builds S (T i) n) :
    Builds S (⋃ i, T i) (Fintype.card ι * n) := by
  classical
  suffices ∀ D : Finset ι, Builds S {f | ∃ i ∈ D, f ∈ T i} (#D * n) by
    rw [← card_univ]
    refine (this univ).read ?_
    intro f hf
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hf
    exact Or.inl ⟨i,mem_univ _,hi⟩
  intro D
  induction D using Finset.induction_on with
  | empty =>
    apply Builds.wire
    simp [Supplies]
  | @insert i D hi ih =>
    rw [card_insert_of_notMem hi, add_mul, one_mul]
    refine (ih.join (h i)).read ?_
    rintro f ⟨j,hj,hf⟩
    apply Or.inl
    rcases mem_insert.mp hj with rfl|hm
    · exact Or.inr hf
    · exact Or.inl ⟨j,hm,hf⟩

theorem Builds.table [Fintype ι] (f : ι → X → R) (h : ∀ i, Builds S {f i} n) :
    Builds S (Set.range f) (Fintype.card ι * n) := by
  refine (Builds.batch (fun i ↦ {f i}) h).read ?_
  rintro _ ⟨i,rfl⟩
  exact Or.inl (Set.mem_iUnion.mpr ⟨i,rfl⟩)

theorem Builds.sum [Fintype ι] (f : ι → X → R) (h : ∀ i, Builds S {f i} n) :
    Builds S {fun x ↦ ∑ i, f i x} (Fintype.card ι * (n+1)) := by
  classical
  suffices ∀ D : Finset ι, Builds S {fun x ↦ ∑ i ∈ D, f i x} (#D * (n+1)) by
    simpa only [card_univ] using this univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    apply Builds.wire
    rintro _ rfl
    simp only [sum_empty]
    exact Ready.const _
  | @insert i D hi ih =>
    simp only [sum_insert hi, card_insert_of_notMem hi, add_mul, one_mul]
    rw [show #D * (n+1) + (n+1) = n + #D * (n+1) + 1 by omega]
    refine ((h i).join ih).chain ?_
    exact Builds.add (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl))

variable {d : ℕ}

theorem convolution_gate {a b : X → Front R d} (ha : ∀ t, Ready S (fun x ↦ a x t))
    (hb : ∀ t, Ready S (fun x ↦ b x t)) (t : Fin (d+1)) :
    Builds S {fun x ↦ convolution (a x) (b x) t} (2 * (d+1)) := by
  unfold convolution
  refine (Builds.sum (n := 1) (fun i : Fin (t.val+1) ↦ fun x ↦
    a x ⟨i.val, by omega⟩ * b x ⟨t.val-i.val, by omega⟩)
    (fun _ ↦ Builds.mul (ha _) (hb _))).weaken ?_
  rw [Fintype.card_fin]
  omega

end SparseCounting.Short.Circuit
