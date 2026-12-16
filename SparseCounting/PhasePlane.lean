import SparseCounting.PhaseGates
import SparseCounting.RectanglePrice

/-!
# Four-leg rules from the spectral plane

These rules state the part of the geometric input used in the
two-phase argument. Each leg has its own position. A label already
present at X,Y can also be used at Z for the triangle excess times
the logarithm of its dimension. The two uses here are moving input
legs and applying a joint multiplier at a common auxiliary site.

The rules do not postulate a price for a Fourier matrix.
-/

noncomputable section
open Matrix
namespace SparseCounting
namespace Fourier
namespace Plane

abbrev Point := ℝ × ℝ

def len (x y : Point) := Real.sqrt ((x.1-y.1)^2 + (x.2-y.2)^2)
def excess (x y z : Point) := (len x z + len y z - len x y)/2
def semi (x y z : Point) := (len x z + len y z + len x y)/2

def left (w l : ℝ) : Point := (-w/2,l)
def right (w l : ℝ) : Point := (w/2,l)

def ones (A B K : Type) [Field K] : Matrix A B K := Matrix.of fun _ _ ↦ 1

/-- The price of a four-legged tensor at a placement in the plane. -/
abbrev Cost (K : Type) := ∀ {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D],
  Gate A B C D K → Point → Point → Point → Point → ℝ

variable {K : Type} [Field K]

/-- Composing gates contracts the matching legs at the two intermediate
sites. Separate linear maps on the external legs are local. -/
structure Contractions (H : Cost K) : Prop where
  pre : ∀ {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] (U : Matrix I A K) (V : Matrix J B K) (X : Gate A B C D K),
    separate U V * X ≠ 0 → ∀ a b c d, H (separate U V * X) a b c d ≤ H X a b c d
  post : ∀ {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] (X : Gate A B C D K) (U : Matrix C I K) (V : Matrix D J K),
    X * separate U V ≠ 0 → ∀ a b c d, H (X * separate U V) a b c d ≤ H X a b c d
  join : ∀ {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype I] [Fintype J] (X : Gate A B I J K) (Y : Gate I J C D K),
    X * Y ≠ 0 → ∀ a b c d u v, H (X * Y) a b c d ≤ H X a b u v + H Y u v c d

/-- Wire, copying and relabeling rules for a fixed square format.
The common dimension has logarithm m. -/
structure Copying (H : Cost K) (A B : Type) [Fintype A] [Fintype B] (m : ℝ) : Prop where
  wires : ∀ a b c d, H (phase (ones A B K)) a b c d = (len a c + len b d)*m
  reorder : ∀ (T : Matrix A B K) a b c d, H (swap T) a b d c = H (phase T) a b c d
  move : ∀ {T : Matrix A B K}, T ≠ 0 → ∀ a b c d p q,
    H (phase T) p q c d ≤ H (phase T) a b c d + (excess a c p + excess b d q)*m
  weight : ∀ (T D : Matrix A B K), entryMul T D ≠ 0 → ∀ a b c d z,
    H (phase (entryMul T D)) a b c d ≤ H (phase T) a b c d +
      (excess a c z + excess b d z)*m

variable {A B : Type} [Fintype A] [Fintype B]

def rect (H : Cost K) (T : Matrix A B K) (l w : ℝ) :=
  H (phase T) (left w l) (right w l) (left w 0) (right w 0)

/-- Two-site prices, subadditivity in the positions, and the spectral
sum inequality at a fixed rectangular placement. -/
structure Placement (H : Cost K) (A B : Type) [Fintype A] [Fintype B] : Prop where
  rank : ∀ {T : Matrix A B K}, T ≠ 0 → ∀ {w}, 0 ≤ w → rect H T 0 w = w * Real.logb 2 T.rank
  support : ∀ {T : Matrix A B K}, T ≠ 0 → ∀ {l}, 0 ≤ l →
    rect H T l 0 = l * Real.logb 2 (supportSize T)
  positions : ∀ {X : Gate A B A B K}, X ≠ 0 → ∀ a b c d p q u v,
    H X (a+p) (b+q) (c+u) (d+v) ≤ H X a b c d + H X p q u v
  spectral : ∀ {X Y : Gate A B A B K}, X ≠ 0 → Y ≠ 0 → X+Y ≠ 0 →
    ∀ {l w : ℝ}, 0 ≤ l → 0 ≤ w → 0 < l+w →
    let g (Z : Gate A B A B K) :=
      (2 : ℝ)^(H Z (left w l) (right w l) (left w 0) (right w 0)/(l+w))
    g (X+Y) ≤ g X + g Y

end Plane
end Fourier
end SparseCounting
