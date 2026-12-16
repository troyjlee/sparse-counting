import SparseCounting.WideWindowBuild
import SparseCounting.WideWindowEntry

/-!
# Uniform generation cost for every local window weight

The two directions require only the chosen root, with zero and ±1.
The bound is linear in the order and in the local copy count.
-/

noncomputable section
namespace SparseCounting.Wide.Window.Step
open Cyclo Sector

variable (e : Step) {A : Type*} [CommRing A] {q : ℕ}

theorem feed_ready (S : Set A) (i : e.Index) (y : Fin (e.inDim i)) :
    (∀ j k, Ready S ((e.feed A i y).1 j k)) ∧ (∀ k, Ready S ((e.feed A i y).2 k)) := by
  cases i with
  | none => exact ⟨fun _ _ => .zero,fun k => unit_ready y k⟩
  | some j => exact ⟨fun d k => cell_ready j d y k,fun _ => .zero⟩

theorem inWeight_build {S : Set A} {r : A} (hr : Builds S {r} q)
    (i : e.Index) (y : Fin (e.inDim i)) (h : Fin e.c) (k : Fin (e.b+1)) :
    Builds S {e.inWeight r i y h k} (q+4) := by
  obtain ⟨hp,hq⟩ := e.feed_ready S i y
  exact encode_build hr (table_ready hp) (poly_ready hq) e.b h.val k.val

theorem outWeight_build {S : Set A} {r : A} (hr : Builds S {r} q)
    (i : e.Index) (z : Fin (e.outDim i)) (h : Fin e.c) (k : Fin (e.a+(e.b+1)-1)) :
    Builds S {e.outWeight r i z h k} (q+4*e.c+6) := by
  have hw (i j : ℕ) : Ready S ((table (cell A h k) i).coeff j) :=
    table_ready (fun m n => cell_ready h m k n) i j
  cases i with
  | none =>
    exact (build_mul hr (aggregate_build hw e.c (e.a+e.b-1+z.val))).weaken (by omega)
  | some j =>
    exact (recover_build hw e.c (e.a+e.b-1) j.val z.val).weaken (by omega)

variable {S : Set (Ext A q)}

theorem inWeight_cost (hz : Ready S (zeta A q)) (hq : 0 < q) (t : ℕ)
    (i : e.Index) (y : Fin (e.inDim i)) (h : Fin e.c) (k : Fin (e.b+1)) :
    Builds S {e.inWeight (zeta A q^t) i y h k} (q+4*e.c+6) :=
  (e.inWeight_build (build_periodic_pow hz hq (zeta_pow A hq) t) i y h k).weaken (by omega)

theorem outWeight_cost (hz : Ready S (zeta A q)) (hq : 0 < q) (t : ℕ)
    (i : e.Index) (z : Fin (e.outDim i)) (h : Fin e.c) (k : Fin (e.a+(e.b+1)-1)) :
    Builds S {e.outWeight (↑(node A hq t)⁻¹ : Ext A q) i z h k} (q+4*e.c+6) := by
  rw [node_inv,← pow_mul]
  exact e.outWeight_build (build_periodic_pow hz hq (zeta_pow A hq) _) i z h k

end SparseCounting.Wide.Window.Step
