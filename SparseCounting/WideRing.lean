import SparseCounting.WideAssembly
import SparseCounting.WideWindowSourceKind
import SparseCounting.WideWindowTargetKind

/-!
# Near-quadratic short rectangular multiplication over commutative rings

Every fixed real exponent below one half is admitted. For each shape
there is one division-free circuit in the free commutative ring over ℤ.
Only 0, 1 and -1 are free. The circuit specializes to every commutative
ring with identity, including rings with zero divisors.
-/

noncomputable section
namespace SparseCounting.Wide
namespace Window.Tree

variable {s : Shape} {t : Tree s} {N M u q : ℕ}

theorem Valid.local_map (ht : t.Valid M u) (hq : M^(2*u+2) < q)
    (R : Type*) [CommRing R] (v : t.Node) :
    t.AtNode M u q (Cyclo.zeta R q) v := by
  have h := Net.rel_iff.mpr ⟨(ht.nodeMap R hq v).orient (t.step v).o⟩
  rw [Step.source_kind,Step.target_kind] at h
  unfold AtNode required produced
  rw [copies_card]
  exact h

/-- The unsymmetrized restriction of the entire tree, with all three
linear maps charged in the two-operation circuit model. -/
theorem maps (hN : 2 ≤ N) (t : Tree (.Z N N)) (u : ℕ) : t.Maps u := by
  refine ⟨mapDegree u,max (2*N) (Fintype.card t.Node),?_⟩
  intro M hM g q hq n m
  exact maps_of_nodes hN hM hq n m (g.toValid.local_map hq.1 _)

end Window.Tree

theorem fast {α : ℝ} (ha : α < 1/2) : Fast α :=
  Window.fast_of_maps ha (fun _ hN t u _ ↦ Window.Tree.maps hN t u)

end SparseCounting.Wide

namespace SparseCounting
open Wide
open Short.Circuit (Inputs entries)

/-- The constants C and d depend only on the width exponent. There is a
single integer trace for all outputs and all commutative coefficient rings.
The bound counts every addition and multiplication, including those used
to construct nontrivial constants. -/
theorem rectangular_ring_circuit {α : ℝ} (ha : α < 1/2) :
    ∃ C d : ℕ, ∀ n m : ℕ, 0 < n → (m : ℝ) ≤ (n : ℝ)^α →
      let cost := n^2*(C*(Nat.clog 2 n+1)^d)
      Universal n m cost ∧
      ∀ (R : Type*) [CommRing R],
        Builds (entries (fun x : Inputs R n (Fin m) ↦ x.1) ∪
                entries (fun x : Inputs R n (Fin m) ↦ x.2))
          (entries (fun x : Inputs R n (Fin m) ↦ x.1*x.2)) cost := by
  obtain ⟨C,d,h⟩ := Wide.fast ha
  refine ⟨C,d,fun n m hn hm ↦ ?_⟩
  have hu := h n m hn hm
  exact ⟨hu,fun R _ ↦ hu.all_inputs R⟩

end SparseCounting
