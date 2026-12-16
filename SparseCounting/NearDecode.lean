import SparseCounting.NearTest

/-!
# Returning database indices

The padding consists of copies of a genuine row. Search the decision
table for a least positive threshold, then scan only the selected group.
Neither step needs uniqueness of a minimizer.
-/

noncomputable section
open Finset
namespace SparseCounting.Nearest

variable {N d g h : ℕ}

def locate (cap : N ≤ g*h) (i : Fin N) : Fin g × Fin h :=
  finProdFinEquiv.symm (Fin.castLE cap i)

def index (N : ℕ) [NeZero N] (a : Fin g) (b : Fin h) : Fin N :=
  if hl : (finProdFinEquiv (a,b)).val < N then ⟨_, hl⟩ else 0

def padded [NeZero N] (Y : Fin N → Bits d) (a : Fin g) (b : Fin h) := Y (index N a b)

theorem index_locate [NeZero N] (cap : N ≤ g*h) (i : Fin N) :
    index N (locate cap i).1 (locate cap i).2 = i := by
  unfold index
  rw [Prod.mk.eta, locate, Equiv.apply_symm_apply, dite_eq_left (show (Fin.castLE cap i).val < N from i.isLt)]
  rfl

variable {ι : Type} [Fintype ι] [Nonempty ι]

def pick (f : ι → ℕ) : ι :=
  (univ.exists_min_image f univ_nonempty).choose

theorem pick_le (f : ι → ℕ) (i : ι) : f (pick f) ≤ f i :=
  (univ.exists_min_image f univ_nonempty).choose_spec.2 i (mem_univ _)

def Optimal (x : Bits d) (Y : Fin N → Bits d) (i : Fin N) :=
  ∀ j, distance x (Y i) ≤ distance x (Y j)

def scan [NeZero N] (x : Bits d) (Y : Fin N → Bits d) :=
  pick fun j ↦ (distance x (Y j)).val

theorem scan_spec [NeZero N] (x : Bits d) (Y : Fin N → Bits d) :
    Optimal x Y (scan x Y) :=
  fun j ↦ pick_le (fun k ↦ (distance x (Y k)).val) j

abbrev Decisions (h d : ℕ) := Fin h → Fin (d+1) → Prop

open scoped Classical in
def score (D : Decisions h d) (a : Fin h × Fin (d+1)) :=
  if D a.1 a.2 then a.2.val else d+1

variable [NeZero N] [NeZero g] [NeZero h]

def decode (g : ℕ) [NeZero g] (x : Bits d) (Y : Fin N → Bits d) (D : Decisions h d) : Fin N :=
  let b := (pick (score D)).1
  index N b (scan x (padded Y b : Fin g → Bits d))

theorem decode_spec (cap : N ≤ h*g) (x : Bits d) (Y : Fin N → Bits d)
    (D : Decisions h d) (hd : ∀ b t, D b t = hit x (padded Y b : Fin g → Bits d) t) :
    Optimal x Y (decode (g := g) x Y D) := by
  classical
  intro j
  let t := distance x (Y j)
  let a := pick (score D)
  have hx : D (locate cap j).1 t := by
    rw [hd]
    refine ⟨(locate cap j).2, ?_⟩
    change distance x (Y (index N _ _)) ≤ t
    rw [index_locate]
  have ha : score D a ≤ t.val :=
    (pick_le (score D) ((locate cap j).1, t)).trans_eq (by simp [score, hx])
  have hy : D a.1 a.2 := by
    by_contra hn
    simp [score,hn] at ha
    exact Nat.not_le_of_gt t.isLt ha
  have hu : a.2 ≤ t := by simpa [score,hy] using ha
  rw [hd] at hy
  obtain ⟨k,hk⟩ := hy
  exact (scan_spec x (padded Y a.1 : Fin g → Bits d) k).trans (hk.trans hu)

end SparseCounting.Nearest
