import SparseCounting.ShortKernelCircuit

/-!
# Wiring dense blocks and padded tiles

All choices of representatives and all padding depend only on the
layout. Each encoded entry is a wire to an input or to zero. Each
output of a tile is a wire to the kernel for that pair of tiles.
-/

noncomputable section
namespace SparseCounting.Short.Circuit

variable {X R : Type*} {S : Set (X → R)} {m r c : ℕ}
variable {α β : Type*}

def entries (A : X → Matrix α β R) : Set (X → R) :=
  Set.range (fun ij : α × β ↦ fun x ↦ A x ij.1 ij.2)

theorem in_entries (A : X → Matrix α β R) (i : α) (j : β) :
    (fun x ↦ A x i j) ∈ entries A := ⟨(i,j),rfl⟩

variable [CommRing R] (L : Packing m r c)

theorem encode_ready (A : X → Matrix (Edge L) (Middle r) R)
    (ha : ∀ i j, Ready S (fun x ↦ A x i j)) (u v : Word m Cell) :
    Ready S (fun x ↦ L.encode (A x) u v) := by
  unfold Packing.encode
  dsimp only
  split_ifs
  · exact ha _ _
  · exact Ready.const _
  · exact Ready.const _

theorem block (A : X → Matrix (Edge L) (Middle r) R)
    (B : X → Matrix (Middle r) (Edge L) R)
    (ha : ∀ i j, Ready S (fun x ↦ A x i j)) (hb : ∀ i j, Ready S (fun x ↦ B x i j)) :
    Builds S (entries (fun x ↦ L.product (A x) (B x))) (arithmetic m * perOp (4*m)) := by
  have hu (a : Word m In) : Ready S (fun x ↦ L.dataA (A x) a) :=
    encode_ready L A ha (fun i ↦ (a i).1) (fun i ↦ (a i).2)
  have hv (a : Word m In) : Ready S (fun x ↦ L.dataB (B x) a) :=
    encode_ready L (fun x ↦ Matrix.of fun e t ↦ B x (t.2,t.1) e)
      (fun e t ↦ hb (t.2,t.1) e) (fun i ↦ (a i).2) (fun i ↦ (a i).1)
  refine (kernel (fun x ↦ L.dataA (A x)) (fun x ↦ L.dataB (B x)) hu hv).read ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact Or.inl ⟨outKey i.1.val j.1.val (L.addr (i.1,j.2)) (L.addr (j.1,i.2)),rfl⟩

theorem pad_ready (e : α ↪ β) (f : X → α → R)
    (hf : ∀ i, Ready S (fun x ↦ f x i)) (b : β) :
    Ready S (fun x ↦ pad e (f x) b) := by
  by_cases h : ∃ a, e a = b
  · obtain ⟨a,rfl⟩ := h
    simp only [pad,e.injective.extend_apply]
    exact hf a
  · simp only [pad,Function.extend_apply' _ _ _ h]
    exact Ready.const _

variable {h q : ℕ} {ι : Type*} [Fintype ι]

theorem tiles_build (e : Fin h ↪ Fin q × Edge L) (b : ι ↪ Middle r)
    (A : X → Matrix (Fin h) ι R) (B : X → Matrix ι (Fin h) R)
    (ha : ∀ i j, Ready S (fun x ↦ A x i j)) (hb : ∀ i j, Ready S (fun x ↦ B x i j)) :
    Builds S (entries (fun x ↦ A x * B x)) (q^2 * (arithmetic m * perOp (4*m))) := by
  let T (p : Fin q × Fin q) := entries (fun x ↦
    L.product (tileA L e b (A x) p.1) (tileB L e b (B x) p.2))
  have ht (p) : Builds S (T p) (arithmetic m * perOp (4*m)) := by
    apply block
    · intro i k
      exact pad_ready b (fun x t ↦ pad e (fun j ↦ A x j t) (p.1,i))
        (fun t ↦ pad_ready e (fun x j ↦ A x j t) (fun j ↦ ha j t) _) k
    · intro k j
      exact pad_ready b (fun x t ↦ pad e (fun u ↦ B x t u) (p.2,j))
        (fun t ↦ pad_ready e (fun x u ↦ B x t u) (hb t) _) k
  have hall := Builds.batch T ht
  rw [Fintype.card_prod,Fintype.card_fin,← sq] at hall
  simp_rw [← tiled_eq L e b]
  refine hall.read ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact Or.inl (Set.mem_iUnion.mpr ⟨((e i).1,(e j).1),⟨((e i).2,(e j).2),rfl⟩⟩)

end SparseCounting.Short.Circuit
