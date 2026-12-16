import SparseCounting.WideCyclic

/-!
# Compiling a cyclotomic computation to gates over the base ring

Simulate the entire circuit once, retaining representatives for shared
wires. The initial signals are base inputs and powers of the root.
Only the final scalar outputs need to be decoded.
-/

noncomputable section
namespace SparseCounting.Wide.Cyclo

variable {R : Type*} [CommRing R] {q : ℕ} {S U : Set R} {T V : Set (Ext R q)}
  {n : ℕ} {f : Ext R q}

def Rep (S : Set R) (f : Ext R q) : Prop :=
  ∃ u : Fin q → R, value u = f ∧ ∀ i, Ready S (u i)

def source (q : ℕ) (S : Set R) : Set (Ext R q) :=
  (embed R q '' S) ∪ Set.range (fun i : ℕ ↦ zeta R q ^ i)

theorem Rep.lift (h : Rep S f) (hs : Supplies U S) : Rep U f := by
  obtain ⟨v,hv,h⟩ := h
  exact ⟨v,hv,fun i ↦ (h i).lift hs⟩

variable [NeZero q]

theorem Rep.base {x : R} (hx : Ready S x) : Rep S (embed R q x) := by
  refine ⟨_,value_zero_spike x,fun i ↦ ?_⟩
  unfold spike
  split
  · exact hx
  · exact .zero

theorem Rep.initial : ∀ f ∈ source q S, Rep S f := by
  rintro f (⟨x,hx,rfl⟩|⟨i,rfl⟩)
  · exact .base (.inl hx)
  refine ⟨spike ⟨i%q,Nat.mod_lt _ (NeZero.pos _)⟩ 1,?_,fun j ↦ ?_⟩
  · rw [value_spike,map_one,one_mul]; exact zeta_mod i
  · unfold spike
    split
    · exact .one
    · exact .zero

theorem Rep.ready (ht : ∀ x ∈ T, Rep S x) (hf : Ready T f) : Rep S f := by
  rcases hf with hf|rfl|rfl|rfl
  · exact ht _ hf
  · simpa only [map_zero] using (Rep.base (S := S) (q := q) .zero)
  · simpa only [map_one] using (Rep.base (S := S) (q := q) .one)
  · simpa only [map_neg,map_one] using (Rep.base (S := S) (q := q) .negOne)

theorem simulate (ht : Trace T n V) (hs : ∀ x ∈ T, Rep S x) :
    ∃ U, Builds S U (n*(2*q^2)) ∧ ∀ y ∈ V, Rep U y := by
  induction ht with
  | start => exact ⟨S,Builds.wire (fun _ hi ↦ .inl hi),hs⟩
  | add _ hf hg ih =>
    obtain ⟨U,hu,hr⟩ := ih
    obtain ⟨u,vu,h1⟩ := Rep.ready hr hf
    obtain ⟨v,vv,h2⟩ := Rep.ready hr hg
    rw [Nat.succ_mul]
    refine ⟨_,hu.chain (add_gates h1 h2).keep,?_⟩
    rintro y (rfl|hy)
    · exact ⟨u+v,by rw [value_add,vu,vv],fun i ↦ .inl (.inr ⟨i,rfl⟩)⟩
    exact (hr y hy).lift (fun _ hi ↦ .inl (.inl hi))
  | mul _ hf hg ih =>
    obtain ⟨U,hu,hr⟩ := ih
    obtain ⟨u,vu,h1⟩ := Rep.ready hr hf
    obtain ⟨v,vv,h2⟩ := Rep.ready hr hg
    rw [Nat.succ_mul]
    refine ⟨_,hu.chain (mul_gates h1 h2).keep,?_⟩
    rintro y (rfl|hy)
    · exact ⟨cyc u v,by rw [value_cyc,vu,vv],fun i ↦ .inl (.inr ⟨i,rfl⟩)⟩
    exact (hr y hy).lift (fun _ hi ↦ .inl (.inl hi))

theorem compile (h : Builds (source q S) V n) :
    ∃ U, Builds S U (n*(2*q^2)) ∧ ∀ y ∈ V, Rep U y := by
  obtain ⟨a,ha,T,ht,hv⟩ := h
  obtain ⟨U,hu,hr⟩ := simulate ht Rep.initial
  exact ⟨U,hu.weaken (Nat.mul_le_mul_right _ ha),fun y hy ↦ Rep.ready hr (hv y hy)⟩

variable {ι : Type*} [Fintype ι]

/-- Every scalar output takes a subtraction, also in positive characteristic. -/
theorem descend {p k : ℕ} (hp : p.Prime) (y : ι → R)
    (h : Builds (source (p^(k+1)) S)
      (Set.range (fun i ↦ embed R (p^(k+1)) (y i))) n) :
    Builds S (Set.range y) (n*(2*(p^(k+1))^2)+Fintype.card ι*2) := by
  let : NeZero (p^(k+1)) := ⟨(pow_pos hp.pos _).ne'⟩
  obtain ⟨U,hu,hr⟩ := compile h
  refine hu.chain (Builds.table y (fun i ↦ ?_))
  obtain ⟨v,hv,h⟩ := hr _ ⟨i,rfl⟩
  rw [← read_scalar hp v hv]
  exact Builds.sub (h _) (h _)

end SparseCounting.Wide.Cyclo
