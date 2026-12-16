import SparseCounting.WideCycloContraction
import SparseCounting.WideContract

/-!
# The two nets of a single window step

The source describes the powered parent convolution, with independent
copies. The target keeps exactly the diagonal labels and the appropriate
ordinary or exchanged convolution at each grouped child slot.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window.Step
open TypeCount Cyclo

variable (e : Step) {m q κ B T : ℕ} {n : e.Index → ℕ}

abbrev nodeSource (q κ B T m : ℕ) : Net where
  X := e.SharedRow q κ B T m
  Y := e.InRow q κ B T m
  Z := e.OutRow q κ B T m
  I := Copies q κ B T × (Fin m → Fin e.a) × (Fin m → Fin e.c × Fin (e.b+1))
  fx := inferInstance
  fy := inferInstance
  fz := inferInstance
  fi := inferInstance
  x p := (p.1,p.2.1)
  y p := (p.1,p.2.2)
  z p := (p.1,e.parentOutput p.2.1 p.2.2)

def childMatch (i : e.Index) (x : Fin e.a) (y z : ℕ) : Prop :=
  match i with
  | some _ => x.val + y = z
  | none => x.val + z = y

def nodeMatch (x : e.SharedCol m n) (y : e.InCol κ T m n) (z : e.OutCol κ T m n) :=
  (x.1 = y.1.1 ∧ y.1.1 = z.1.1 ∧ y.2 = z.2) ∧
    ∀ i : e.Index, ∀ j : Fin (n i),
      e.childMatch i (x.2 ⟨i,j⟩) (y.1.2 ⟨i,j⟩).val (z.1.2 ⟨i,j⟩).val

abbrev nodeTarget (κ T m : ℕ) (n : e.Index → ℕ) : Net where
  X := e.SharedCol m n
  Y := e.InCol κ T m n
  Z := e.OutCol κ T m n
  I := {p : e.SharedCol m n × e.InCol κ T m n × e.OutCol κ T m n //
    e.nodeMatch p.1 p.2.1 p.2.2}
  fx := inferInstance
  fy := inferInstance
  fz := inferInstance
  fi := by classical exact inferInstance
  x p := p.val.1
  y p := p.val.2.1
  z p := p.val.2.2

end SparseCounting.Wide.Window.Step
