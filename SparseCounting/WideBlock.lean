import SparseCounting.WideBase

/-!
# Wiring dense blocks and padded tiles

All choices of representatives and all padding depend only on the
layout. Each encoded entry is a wire to an input or to zero. Each
output of a tile is a wire to the kernel for that pair of tiles.
-/

noncomputable section
namespace SparseCounting.Wide.Base
open Short
open Short.Circuit (perOp)

variable {R : Type*} {S : Set R} {m r c : ℕ}
variable {α β : Type*}

def entries (A : Matrix α β R) : Set R :=
  Set.range (fun ij : α × β ↦ A ij.1 ij.2)

theorem in_entries (A : Matrix α β R) (i : α) (j : β) :
    (A i j) ∈ entries A := ⟨(i,j),rfl⟩

variable [CommRing R] (L : Packing m r c)

theorem encode_ready (A : Matrix (Edge L) (Middle r) R)
    (ha : ∀ i j, Ready S (A i j)) (u v : Word m Cell) :
    Ready S (L.encode A u v) := by
  unfold Packing.encode
  dsimp only
  split_ifs
  · exact ha _ _
  · exact Ready.zero
  · exact Ready.zero

theorem block (A : Matrix (Edge L) (Middle r) R)
    (B : Matrix (Middle r) (Edge L) R)
    (ha : ∀ i j, Ready S (A i j)) (hb : ∀ i j, Ready S (B i j)) :
    Builds S (entries (L.product A B)) (arithmetic m * perOp (4*m)) := by
  have hu (a : Word m In) : Ready S (L.dataA A a) :=
    encode_ready L A ha (fun i ↦ (a i).1) (fun i ↦ (a i).2)
  have hv (a : Word m In) : Ready S (L.dataB B a) :=
    encode_ready L (Matrix.of fun e t ↦ B (t.2,t.1) e)
      (fun e t ↦ hb (t.2,t.1) e) (fun i ↦ (a i).2) (fun i ↦ (a i).1)
  refine (kernel (L.dataA A) (L.dataB B) hu hv).read ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact Or.inl ⟨outKey i.1.val j.1.val (L.addr (i.1,j.2)) (L.addr (j.1,i.2)),rfl⟩

theorem pad_ready (e : α ↪ β) (f : α → R)
    (hf : ∀ i, Ready S (f i)) (b : β) :
    Ready S (pad e f b) := by
  by_cases h : ∃ a, e a = b
  · obtain ⟨a,rfl⟩ := h
    simp only [pad,e.injective.extend_apply]
    exact hf a
  · simp only [pad,Function.extend_apply' _ _ _ h]
    exact Ready.zero

variable {h q : ℕ} {ι : Type*} [Fintype ι]

theorem tiles_build (e : Fin h ↪ Fin q × Edge L) (b : ι ↪ Middle r)
    (A : Matrix (Fin h) ι R) (B : Matrix ι (Fin h) R)
    (ha : ∀ i j, Ready S (A i j)) (hb : ∀ i j, Ready S (B i j)) :
    Builds S (entries (A * B)) (q^2 * (arithmetic m * perOp (4*m))) := by
  let T (p : Fin q × Fin q) := entries (L.product (tileA L e b A p.1) (tileB L e b B p.2))
  have ht (p) : Builds S (T p) (arithmetic m * perOp (4*m)) := by
    apply block
    · intro i k
      exact pad_ready b (fun t ↦ pad e (fun j ↦ A j t) (p.1,i))
        (fun t ↦ pad_ready e (fun j ↦ A j t) (fun j ↦ ha j t) _) k
    · intro k j
      exact pad_ready b (fun t ↦ pad e (fun u ↦ B t u) (p.2,j))
        (fun t ↦ pad_ready e (fun u ↦ B t u) (hb t) _) k
  have hall := Builds.batch T ht
  rw [Fintype.card_prod,Fintype.card_fin,← sq] at hall
  simp_rw [← tiled_eq L e b]
  refine hall.read ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact Or.inl (Set.mem_iUnion.mpr ⟨((e i).1,(e j).1),⟨((e i).2,(e j).2),rfl⟩⟩)

/-- The entire 0.172 base case uses only 0, 1 and -1. -/
theorem short (hh : 0 < h) (hw : (Fintype.card ι)^250 ≤ h^43)
    (A : Matrix (Fin h) ι R) (B : Matrix ι (Fin h) R)
    (ha : ∀ i j, Ready S (A i j)) (hb : ∀ i j, Ready S (B i j)) :
    Builds S (entries (A * B)) (Short.Circuit.constant * (Nat.clog 2 h + 1)^5 * h^2) := by
  let e : Fin h ↪ Fin (tiles (depth h)) × Edge (layout (depth h)) :=
    place (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; exact (size_bounds hh).1)
  let b : ι ↪ Middle (depth h) := place (width_172 hh hw)
  exact (tiles_build (layout (depth h)) e b A B ha hb).weaken (Short.Circuit.final_gates hh)

theorem leaf (hh : 0 < h) (hw : (Fintype.card ι)^8 ≤ h)
    (A : Matrix (Fin h) ι R) (B : Matrix ι (Fin h) R)
    (ha : ∀ i j, Ready S (A i j)) (hb : ∀ i j, Ready S (B i j)) :
    Builds S (entries (A * B)) (Short.Circuit.constant * (Nat.clog 2 h + 1)^5 * h^2) := by
  refine short hh ?_ A B ha hb
  by_cases hw0 : Fintype.card ι = 0
  · simp [hw0]
  calc
    _ ≤ (Fintype.card ι)^(8*32) :=
      Nat.pow_le_pow_right (Nat.pos_of_ne_zero hw0) (by decide)
    _ = ((Fintype.card ι)^8)^32 := pow_mul _ _ _
    _ ≤ h^32 := Nat.pow_le_pow_left hw 32
    _ ≤ h^43 := Nat.pow_le_pow_right hh (by decide)

end SparseCounting.Wide.Base
