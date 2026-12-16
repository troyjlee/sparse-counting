import SparseCounting.ShortProducts

/-!
# Fan-in two arithmetic circuits with sharing

A signal is a function of the whole input. A trace starts from the
input signals and adjoins one sum or product at each step. Constants
are free and all signals remain available. The same trace must
produce every requested output, simultaneously on every input.
-/

namespace SparseCounting.Short.Circuit

variable {X R : Type*}
variable {S T U : Set (X → R)} {f g : X → R} {m n : ℕ}

def Ready (S : Set (X → R)) (f : X → R) : Prop :=
  f ∈ S ∨ ∃ c, f = fun _ ↦ c

def Supplies (S T : Set (X → R)) : Prop := ∀ f ∈ T, Ready S f

theorem Ready.const (c : R) : Ready S (fun _ ↦ c) := Or.inr ⟨c,rfl⟩

theorem Ready.lift (hf : Ready T f) (h : Supplies S T) : Ready S f :=
  hf.elim (h _) Or.inr

theorem Supplies.trans (h : Supplies S T) (k : Supplies T U) : Supplies S U :=
  fun x hx ↦ (k x hx).lift h

theorem Supplies.insert (h : Supplies S T) (f : X → R) :
    Supplies (insert f S) (insert f T) := by
  rintro g (rfl|hg)
  · exact Or.inl (Set.mem_insert _ _)
  · exact (h _ hg).lift fun _ hx ↦ Or.inl (Set.mem_insert_of_mem _ hx)

inductive Trace [CommRing R] (S : Set (X → R)) : ℕ → Set (X → R) → Prop where
  | start : Trace S 0 S
  | add {n : ℕ} {T : Set (X → R)} {f g : X → R} : Trace S n T → Ready T f → Ready T g →
      Trace S (n+1) (insert (fun x ↦ f x + g x) T)
  | mul {n : ℕ} {T : Set (X → R)} {f g : X → R} : Trace S n T → Ready T f → Ready T g →
      Trace S (n+1) (insert (fun x ↦ f x * g x) T)

variable [CommRing R]

def Builds (S T : Set (X → R)) (n : ℕ) : Prop :=
  ∃ m ≤ n, ∃ U, Trace S m U ∧ Supplies U T

theorem Trace.keeps (h : Trace S n T) : S ⊆ T := by
  induction h with
  | start => exact Set.Subset.rfl
  | add _ _ _ ih | mul _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

/-- Append a trace to one already supplying all its inputs. -/
theorem Trace.append {V : Set (X → R)} (h : Trace S n T) (hk : Trace U m V)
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
    Builds S {fun x ↦ f x + g x} 1 := by
  refine ⟨1,le_rfl,_,Trace.add Trace.start hf hg,?_⟩
  rintro _ rfl
  exact Or.inl (Set.mem_insert _ _)

theorem Builds.mul (hf : Ready S f) (hg : Ready S g) :
    Builds S {fun x ↦ f x * g x} 1 := by
  refine ⟨1,le_rfl,_,Trace.mul Trace.start hf hg,?_⟩
  rintro _ rfl
  exact Or.inl (Set.mem_insert _ _)

end SparseCounting.Short.Circuit
