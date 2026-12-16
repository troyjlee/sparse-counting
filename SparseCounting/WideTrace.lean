import SparseCounting.ShortCircuit

/-!
# Fan-in two arithmetic circuits with sharing

A signal is an element of any commutative ring, in particular the
free commutative ring on the inputs. A trace starts from the
input signals and adjoins one sum or product at each step. Only zero, one and minus one
are free and all signals remain available. The same trace must
produce every requested output, simultaneously on every input.
-/

namespace SparseCounting.Wide

variable {R : Type*} [CommRing R]
variable {S T U : Set R} {f g : R} {m n : ℕ}

def Ready (S : Set R) (f : R) : Prop :=
  f ∈ S ∨ f = 0 ∨ f = 1 ∨ f = -1

def Supplies (S T : Set R) : Prop := ∀ f ∈ T, Ready S f

theorem Ready.zero : Ready S 0 := Or.inr (.inl rfl)
theorem Ready.one : Ready S 1 := Or.inr (.inr (.inl rfl))
theorem Ready.negOne : Ready S (-1) := Or.inr (.inr (.inr rfl))

theorem Ready.lift (hf : Ready T f) (h : Supplies S T) : Ready S f :=
  hf.elim (h _) Or.inr

theorem Supplies.trans (h : Supplies S T) (k : Supplies T U) : Supplies S U :=
  fun x hx ↦ (k x hx).lift h

theorem Supplies.insert (h : Supplies S T) (f : R) :
    Supplies (insert f S) (insert f T) := by
  rintro g (rfl|hg)
  · exact Or.inl (Set.mem_insert _ _)
  · exact (h _ hg).lift fun _ hx ↦ Or.inl (Set.mem_insert_of_mem _ hx)

inductive Trace (S : Set R) : ℕ → Set R → Prop where
  | start : Trace S 0 S
  | add {n : ℕ} {T : Set R} {f g : R} : Trace S n T → Ready T f → Ready T g →
      Trace S (n+1) (insert (f + g) T)
  | mul {n : ℕ} {T : Set R} {f g : R} : Trace S n T → Ready T f → Ready T g →
      Trace S (n+1) (insert (f * g) T)

def Builds (S T : Set R) (n : ℕ) : Prop :=
  ∃ m ≤ n, ∃ U, Trace S m U ∧ Supplies U T

theorem Trace.keeps (h : Trace S n T) : S ⊆ T := by
  induction h with
  | start => exact Set.Subset.rfl
  | add _ _ _ ih | mul _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

/-- Append a trace to one already supplying all its inputs. -/
theorem Trace.append {V : Set R} (h : Trace S n T) (hk : Trace U m V)
    (ht : Supplies T U) : ∃ W, Trace S (n+m) W ∧ T ⊆ W ∧ Supplies W V := by
  induction hk with
  | start => exact ⟨T,h,Set.Subset.rfl,ht⟩
  | add _ hf hg ih =>
    obtain ⟨W,hw,htw,hs⟩ := ih
    exact ⟨_,hw.add (hf.lift hs) (hg.lift hs),htw.trans (Set.subset_insert _ _),hs.insert _⟩
  | mul _ hf hg ih =>
    obtain ⟨W,hw,htw,hs⟩ := ih
    exact ⟨_,hw.mul (hf.lift hs) (hg.lift hs),htw.trans (Set.subset_insert _ _),hs.insert _⟩

theorem Builds.wire (h : Supplies S T) : Builds S T n :=
  ⟨0,Nat.zero_le _,S,Trace.start,h⟩

theorem Builds.weaken (h : Builds S T n) (hle : n ≤ m) : Builds S T m := by
  obtain ⟨k,hk,U,hu,ht⟩ := h
  exact ⟨k,hk.trans hle,U,hu,ht⟩

theorem Builds.read (h : Builds S T n) (ht : Supplies T U) : Builds S U n := by
  obtain ⟨k,hk,W,hw,hs⟩ := h
  exact ⟨k,hk,W,hw,hs.trans ht⟩

theorem Builds.chain (h : Builds S T n) (k : Builds T U m) : Builds S U (n+m) := by
  obtain ⟨a,ha,A,ht,hs⟩ := h
  obtain ⟨b,hb,B,hk,hu⟩ := k
  obtain ⟨W,hw,_,hv⟩ := ht.append hk hs
  exact ⟨a+b,Nat.add_le_add ha hb,W,hw,hv.trans hu⟩

theorem Builds.join (h : Builds S T n) (k : Builds S U m) : Builds S (T ∪ U) (n+m) := by
  obtain ⟨a,ha,A,ht,hs⟩ := h
  obtain ⟨b,hb,B,hk,hu⟩ := k
  obtain ⟨W,hw,hp,hv⟩ := ht.append hk (fun _ hi ↦ Or.inl (ht.keeps hi))
  refine ⟨a+b,Nat.add_le_add ha hb,W,hw,?_⟩
  rintro f (hf|hf)
  · exact (hs _ hf).lift (fun _ hi ↦ Or.inl (hp hi))
  · exact hv.trans hu _ hf

theorem Builds.add (hf : Ready S f) (hg : Ready S g) :
    Builds S {f + g} 1 := by
  refine ⟨1,le_rfl,_,Trace.add Trace.start hf hg,?_⟩
  rintro _ rfl
  exact Or.inl (Set.mem_insert _ _)

theorem Builds.mul (hf : Ready S f) (hg : Ready S g) :
    Builds S {f * g} 1 := by
  refine ⟨1,le_rfl,_,Trace.mul Trace.start hf hg,?_⟩
  rintro _ rfl
  exact Or.inl (Set.mem_insert _ _)


open Finset
variable {ι : Type*}

theorem Builds.batch [Fintype ι] (T : ι → Set R) (h : ∀ i, Builds S (T i) n) :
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

theorem Builds.table [Fintype ι] (f : ι → R) (h : ∀ i, Builds S {f i} n) :
    Builds S (Set.range f) (Fintype.card ι * n) := by
  refine (Builds.batch (fun i ↦ {f i}) h).read ?_
  rintro _ ⟨i,rfl⟩
  exact Or.inl (Set.mem_iUnion.mpr ⟨i,rfl⟩)

theorem Builds.sum [Fintype ι] (f : ι → R) (h : ∀ i, Builds S {f i} n) :
    Builds S {∑ i, f i} (Fintype.card ι * (n+1)) := by
  classical
  suffices ∀ D : Finset ι, Builds S {∑ i ∈ D, f i} (#D * (n+1)) by
    simpa only [card_univ] using this univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    apply Builds.wire
    rintro _ rfl
    simp only [sum_empty]
    exact Ready.zero
  | @insert i D hi ih =>
    simp only [sum_insert hi, card_insert_of_notMem hi, add_mul, one_mul]
    rw [show #D * (n+1) + (n+1) = n + #D * (n+1) + 1 by omega]
    refine ((h i).join ih).chain ?_
    exact Builds.add (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl))


theorem Builds.keep (h : Builds S T n) : Builds S (S ∪ T) n := by
  simpa using (Builds.wire (n := 0) (S := S) (T := S) fun _ hx ↦ .inl hx).join h

theorem Builds.input (h : Builds S T n) (hs : Supplies U S) : Builds U T n := by
  simpa using (Builds.wire (n := 0) hs).chain h

theorem Builds.single (h : Ready S f) : Builds S {f} n := by
  apply Builds.wire
  rintro _ rfl
  exact h

theorem Builds.sub (hf : Ready S f) (hg : Ready S g) :
    Builds S {f - g} 2 := by
  rw [sub_eq_add_neg, ← neg_one_mul g]
  refine (Builds.mul Ready.negOne hg).keep.chain (m := 1) ?_
  exact Builds.add (hf.lift (fun _ hi ↦ .inl (.inl hi))) (.inl (.inr rfl))

variable {B : Type*} [CommRing B]

theorem Ready.map (h : Ready S f) (φ : R →+* B) : Ready (φ '' S) (φ f) := by
  rcases h with h|rfl|rfl|rfl
  · exact .inl ⟨_,h,rfl⟩
  · rw [map_zero]; exact .zero
  · rw [map_one]; exact .one
  · rw [map_neg,map_one]; exact .negOne

theorem Trace.map (h : Trace S n T) (φ : R →+* B) : Trace (φ '' S) n (φ '' T) := by
  induction h with
  | start => exact .start
  | add _ hf hg ih =>
    rw [Set.image_insert_eq, map_add]
    exact .add ih (hf.map φ) (hg.map φ)
  | mul _ hf hg ih =>
    rw [Set.image_insert_eq, map_mul]
    exact .mul ih (hf.map φ) (hg.map φ)

/-- Apply any ring homomorphism to every wire of the same trace. -/
theorem Builds.map (h : Builds S T n) (φ : R →+* B) : Builds (φ '' S) (φ '' T) n := by
  obtain ⟨a,ha,V,hv,ht⟩ := h
  refine ⟨a,ha,_,hv.map φ,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (ht y hy).map φ

end SparseCounting.Wide
