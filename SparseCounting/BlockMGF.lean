import SparseCounting.CenteredMGF
import SparseCounting.Scale

/-!
# Independence across blocks and the cost of one block

Each block computation may use every bit in its row. Disjoint rows are
independent. Within a row the quotient and the remainder may be dependent.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset

namespace SparseCounting

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A function of one row is independent of a sum of functions of other
rows. The functions are automatically measurable on finite tuples of naturals. -/
theorem row_indep {I J : Type} [Fintype J] (X : I × J → Ω → ℕ)
    (hm : ∀ a, Measurable (X a)) (hi : iIndepFun X μ) (F : I → (J → ℕ) → ℝ)
    (i : I) (S : Finset I) (hn : i ∉ S) :
    IndepFun (fun ω ↦ F i (fun j ↦ X (i, j) ω))
      (fun ω ↦ ∑ a ∈ S, F a (fun j ↦ X (a, j) ω)) μ := by
  classical
  let U := ({i} : Finset I) ×ˢ (univ : Finset J)
  let V := S ×ˢ (univ : Finset J)
  have hd : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a, j⟩ ha hb
    have he : a = i := mem_singleton.mp (mem_product.mp ha).1
    exact hn (he ▸ (mem_product.mp hb).1)
  let f (w : U → ℕ) := F i (fun j ↦ w ⟨(i, j), by simp [U]⟩)
  let g (w : V → ℕ) := ∑ a : S, F a.val
    (fun j ↦ w ⟨(a.val, j), mem_product.mpr ⟨a.property, mem_univ _⟩⟩)
  have he := (hi.indepFun_finset U V hd hm).comp
    (measurable_of_countable f) (measurable_of_countable g)
  refine he.congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun ω ↦ ?_)
  exact Finset.sum_coe_sort S (fun a ↦ F a (fun j ↦ X (a, j) ω))

/-- A single block contributes a multiple of M or a promoted remainder. -/
def contribution (M : ℕ) (b : Bool) (v : ℕ) : ℕ :=
  if b then M * (v % M) else M * (v / M)

def blockScale (M : ℕ) (b : Bool) (s : ℝ) : ℝ :=
  if b then (M : ℝ)^2 else s + M

theorem blockScale_nonneg (M : ℕ) (b : Bool) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ blockScale M b s := by
  cases b <;> simp only [blockScale, Bool.false_eq_true, ↓reduceIte] <;> positivity

theorem Plan.node_sigma (t : Plan) (K M : ℕ) (hM : 0 < M) (k : ℕ) (b : Bool) (j : t.Slot) :
    (Plan.node K M hM t).sigma k (b, j) =
      Real.sqrt K * blockScale M b (t.sigma (half k) j) := by
  cases b <;> rfl

variable [IsProbabilityMeasure μ]

/-- One block. For the high branch subtract the bounded remainder in ℝ.
For the low branch use its range directly. -/
theorem contribution_mgf {M : ℕ} (hM : 0 < M) (b : Bool) (V : Ω → ℕ)
    (hm : Measurable V) {s : ℝ} (hs : 0 ≤ s)
    (hv : CenteredMGF μ (fun ω ↦ (V ω : ℝ)) s) :
    CenteredMGF μ (fun ω ↦ (contribution M b (V ω) : ℝ)) (blockScale M b s) := by
  have hr (ω) : (↑(V ω % M) : ℝ) ≤ M := by exact_mod_cast (Nat.mod_lt (V ω) hM).le
  cases b with
  | false =>
    have hrem : CenteredMGF μ (fun ω ↦ (↑(V ω % M) : ℝ)) M :=
      CenteredMGF.bounded (Nat.cast_nonneg _)
        ((measurable_of_countable (fun v : ℕ ↦ (↑(v % M) : ℝ))).comp hm)
        (fun ω ↦ ⟨Nat.cast_nonneg _, hr ω⟩)
    refine (hv.sub hrem hs (Nat.cast_nonneg _)).congr ?_
    intro ω
    change (V ω : ℝ) - (↑(V ω % M) : ℝ) = ↑(M * (V ω / M))
    rw [sub_eq_iff_eq_add, ← Nat.cast_add, Nat.div_add_mod]
  | true =>
    refine CenteredMGF.bounded (sq_nonneg _)
      ((measurable_of_countable (fun v ↦ (contribution M true v : ℝ))).comp hm) ?_
    intro ω
    refine ⟨Nat.cast_nonneg _, ?_⟩
    change (↑(M * (V ω % M)) : ℝ) ≤ (M : ℝ)^2
    rw [Nat.cast_mul, sq]
    exact mul_le_mul_of_nonneg_left (hr ω) (Nat.cast_nonneg _)

/-- Each bit, including a deterministic padded zero, can use scale one. -/
theorem bit_sum_mgf {I : Type} [Fintype I] (X : I → Ω → ℕ)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (hb : ∀ i ω, X i ω ≤ 1) :
    CenteredMGF μ (fun ω ↦ (↑(∑ i, X i ω) : ℝ)) (Real.sqrt (Fintype.card I)) := by
  let f : I → Ω → ℝ := fun i ω ↦ X i ω
  have hfm (i) : Measurable (f i) :=
    (measurable_of_countable (fun v : ℕ ↦ (v : ℝ))).comp (hm i)
  have hfi : iIndepFun f μ := hi.comp (fun _ (v : ℕ) ↦ (v : ℝ))
    (fun _ ↦ measurable_of_countable _)
  have hf (i) : CenteredMGF μ (f i) 1 := by
    refine CenteredMGF.bounded zero_le_one (hfm i) (fun ω ↦ ⟨Nat.cast_nonneg _, ?_⟩)
    change (X i ω : ℝ) ≤ 1
    exact_mod_cast hb i ω
  have hind (i : I) (S : Finset I) (hn : i ∉ S) :
      IndepFun (f i) (fun ω ↦ ∑ a ∈ S, f a ω) μ := by
    simpa only [← Finset.sum_apply] using (hfi.indepFun_finsetSum_of_notMem hfm hn).symm
  have h := CenteredMGF.partial_sum univ f hind hf
  rw [card_univ, mul_one] at h
  exact h.congr (fun ω ↦ (Nat.cast_sum univ (fun i ↦ X i ω)).symm)

end SparseCounting
