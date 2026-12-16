import SparseCounting.WideCycloMixed
import SparseCounting.WideWindowEmbedding
import SparseCounting.WideWindowWeights
import SparseCounting.WideWindowNode

/-!
# All three transforms at an internal node

The shared map uses the word-dependent permutation and the shared digit
transform. On the other legs, the digit transforms depend on the word.
The resulting sector coordinates embed into full words over the unshared
alphabet. The power of the window kernel then acts on this full box.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window.Step
open TypeCount Cyclo

variable (e : Step) (A : Type*) [CommRing A]
variable {m q κ B T : ℕ} {n : e.Index → ℕ}

abbrev SharedRow (q κ B T m : ℕ) := Copies q κ B T × (Fin m → Fin e.a)
abbrev InRow (q κ B T m : ℕ) :=
  Copies q κ B T × (Fin m → Fin e.c × Fin (e.b+1))
abbrev OutRow (q κ B T m : ℕ) :=
  Copies q κ B T × (Fin m → Fin e.c × Fin (e.a+(e.b+1)-1))

abbrev SharedCol (m : ℕ) (n : e.Index → ℕ) := Word m n × e.Xs n
abbrev InCol (κ T m : ℕ) (n : e.Index → ℕ) := (Word m n × e.Inputs n) × (Fin κ → Fin T)
abbrev OutCol (κ T m : ℕ) (n : e.Index → ℕ) := (Word m n × e.Outputs n) × (Fin κ → Fin T)

def sharedLeg (label : Word m n ↪ (Fin κ → Fin B))
    (s : e.SharedRow q κ B T m) (x : e.SharedCol m n) : Ext A q :=
  Cyclo.shared A s.1.1.1 s.1.1.2 (label x.1) *
    (if s.2 = e.arrangeX x.1 x.2 then 1 else 0)

def inLeg (label : Word m n ↪ (Fin κ → Fin B))
    (s : e.InRow q κ B T m) (x : e.InCol κ T m n) : Ext A q :=
  (∏ p, e.inWeight (zeta A q^s.1.2.val) (x.1.1.val p)
    (e.arrange x.1.1 e.inDim x.1.2 p) (s.2 p).1 (s.2 p).2) *
      second A s.1.1.1 s.1.1.2 (label x.1.1) x.2

def outLeg (hq : 0 < q) (label : Word m n ↪ (Fin κ → Fin B))
    (s : e.OutRow q κ B T m) (x : e.OutCol κ T m n) : Ext A q :=
  (∏ p, e.outWeight (↑(node A hq s.1.2.val)⁻¹ : Ext A q) (x.1.1.val p)
    (e.arrange x.1.1 e.outDim x.1.2 p) (s.2 p).1 (s.2 p).2) *
      third A s.1.1.1 s.1.1.2 (label x.1.1) x.2

/-- The same overhead per row on every leg and in both directions. -/
def nodeFactor (q κ r m : ℕ) := rowFactor q κ r m (e.c*(e.a+e.b+1)) (q+4*e.c+6)

private theorem factor_le {L r : ℕ} (h : L ≤ e.c*(e.a+e.b+1)) :
    rowFactor q κ r m L (q+4*e.c+6) ≤ e.nodeFactor q κ r m :=
  Nat.add_le_add_left (Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ h)) _

theorem sharedLeg_cost (label : Word m n ↪ (Fin κ → Fin B)) (hq : 0 < q) (hT : 0 < T) :
    BiCost (zeta A q) (e.sharedLeg A (q := q) (T := T) label)
      (Fintype.card (e.SharedRow q κ B T m) * e.nodeFactor q κ (B+T-1) m) := by
  have hu : Fintype.card (Word m n) ≤ (B+T-1)^κ := by
    have h := Fintype.card_le_of_injective label label.injective
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
    exact h.trans (Nat.pow_le_pow_left (by omega) _)
  exact repeated_cost hq (source_card q κ B T) hu _
    (shared_label_cost A label hq hT) (e.arrangeX (m := m) (n := n))

theorem inLeg_cost (label : Word m n ↪ (Fin κ → Fin B)) (hq : 0 < q) (hB : 0 < B) :
    BiCost (zeta A q) (e.inLeg A (q := q) (T := T) label)
      (Fintype.card (e.InRow q κ B T m) * e.nodeFactor q κ (B+T-1) m) := by
  let K (t : Fin q) (i : Fin e.c × Fin (e.b+1)) (j : Σ a, Fin (e.inDim a)) :=
    e.inWeight (zeta A q^t.val) j.1 j.2 i.1 i.2
  let G (x : Word m n × e.Inputs n) (s : Source q κ B T) (j : Fin κ → Fin T) :=
    second A s.1 s.2 (label x.1) j
  have h := mixed_cost hq (source_card q κ B T) (by simp) e.inAlphabet K G
    (e.inEmbedding m n) (fun hz _ _ _ ↦ e.inWeight_cost hz hq _ _ _ _ _)
    (fun x ↦ second_cost A hq hB (label x.1))
  exact h.weaken (Nat.mul_le_mul_left _ (e.factor_le (Nat.mul_le_mul_left e.c (by omega))))

theorem outLeg_cost (label : Word m n ↪ (Fin κ → Fin B)) (hq : 0 < q)
    (hgrid : B+T-1 ≤ q) (hB : 0 < B) :
    BiCost (zeta A q) (e.outLeg A (T := T) hq label)
      (Fintype.card (e.OutRow q κ B T m) * e.nodeFactor q κ (B+T-1) m) := by
  let K (t : Fin q) (i : Fin e.c × Fin (e.a+(e.b+1)-1)) (j : Σ a, Fin (e.outDim a)) :=
    e.outWeight (↑(node A hq t.val)⁻¹ : Ext A q) j.1 j.2 i.1 i.2
  let G (x : Word m n × e.Outputs n) (s : Source q κ B T) (k : Fin κ → Fin T) :=
    third A s.1 s.2 (label x.1) k
  have h := mixed_cost hq (source_card q κ B T) (by simp) e.outAlphabet K G
    (e.outEmbedding m n) (fun hz _ _ _ ↦ e.outWeight_cost hz hq _ _ _ _ _)
    (fun x ↦ third_cost A hq hgrid hB (label x.1))
  exact h.weaken (Nat.mul_le_mul_left _ (e.factor_le (Nat.mul_le_mul_left e.c (by omega))))

end SparseCounting.Wide.Window.Step
