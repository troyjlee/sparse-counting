import SparseCounting.WideBlock
import SparseCounting.WideCombine

/-!
# Uniform batches, block grids and zero padding

The side and width can be smaller than the ones supplied by a batch.
The H² products of a batch can be placed in an H by H grid without
any additions. Each output has the same scale.
-/

noncomputable section
namespace SparseCounting.Wide

variable {B : Type*} [CommRing B] {h n m c : ℕ} {S C : Set B} {g : B}

abbrev Left (B : Type*) (n m : ℕ) := Matrix (Fin n) (Fin m) B
abbrev Right (B : Type*) (n m : ℕ) := Matrix (Fin m) (Fin n) B

def cells (g : B) (x : Left B n m) (y : Right B n m) : Set B :=
  Set.range fun p : Fin n × Fin n ↦ g * (x*y) p.1 p.2

def outputs (g : B) (x : Fin h → Left B n m) (y : Fin h → Right B n m) :=
  ⋃ i, cells g (x i) (y i)

def Given (S : Set B) (x : Fin h → Left B n m) (y : Fin h → Right B n m) :=
  (∀ i a b, Ready S (x i a b)) ∧ (∀ i a b, Ready S (y i a b))

def Batch (C : Set B) (h n m : ℕ) (g : B) (c : ℕ) : Prop :=
  ∀ (S : Set B) (x : Fin h → Left B n m) (y : Fin h → Right B n m),
    C ⊆ S → Given S x y → Builds S (outputs g x y) c

theorem Batch.weaken {d : ℕ} (hb : Batch C h n m g c) (hc : c ≤ d) :
    Batch C h n m g d :=
  fun S x y hs hi ↦ (hb S x y hs hi).weaken hc

theorem Batch.leaf (C : Set B) (h : ℕ) (hn : 0 < n) (hm : m^8 ≤ n) :
    Batch C h n m 1 (h*(Short.Circuit.constant*(Nat.clog 2 n+1)^5*n^2)) := by
  intro S x y _ hxy
  conv_rhs => lhs; rw [← Fintype.card_fin h]
  unfold outputs
  refine Builds.batch _ (fun i ↦ ?_)
  have hx := Base.leaf hn (by simpa using hm : (Fintype.card (Fin m))^8 ≤ n)
    (x i) (y i) (hxy.1 i) (hxy.2 i)
  simpa only [cells,one_mul,Base.entries] using hx

theorem Batch.grid {H : ℕ} (hb : Batch C (H*H) n m g c)
    (hs : C ⊆ S) (x : Left B (H*n) m) (y : Right B (H*n) m)
    (hx : ∀ i j, Ready S (x i j)) (hy : ∀ i j, Ready S (y i j)) :
    Builds S (cells g x y) c := by
  let a : Fin (H*H) → Left B n m := fun t ↦
    Matrix.of fun i j ↦ x (finProdFinEquiv ((finProdFinEquiv.symm t).1,i)) j
  let b : Fin (H*H) → Right B n m := fun t ↦
    Matrix.of fun i j ↦ y i (finProdFinEquiv ((finProdFinEquiv.symm t).2,j))
  refine (hb S a b hs ⟨fun _ _ _ ↦ hx _ _,fun _ _ _ ↦ hy _ _⟩).read ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  obtain ⟨⟨r,u⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨s,v⟩,rfl⟩ := finProdFinEquiv.surjective j
  refine .inl (Set.mem_iUnion.mpr ⟨finProdFinEquiv (r,s),⟨(u,v),?_⟩⟩)
  simp only [a,b,Equiv.symm_apply_apply,Matrix.mul_apply,Matrix.of_apply]

theorem Batch.pad {H a b : ℕ} (hb : Batch C (H*H) n m g c) (hs : C ⊆ S)
    (hn : a ≤ H*n) (hm : b ≤ m) (x : Left B a b) (y : Right B a b)
    (hx : ∀ i j, Ready S (x i j)) (hy : ∀ i j, Ready S (y i j)) :
    Builds S (cells g x y) c := by
  let e : Fin a ↪ Fin (H*n) := Fin.castLEEmb hn
  let u : Fin b ↪ Fin m := Fin.castLEEmb hm
  let A : Left B (H*n) m := Matrix.of fun i k ↦
    Short.pad u (fun l ↦ Short.pad e (fun j ↦ x j l) i) k
  let D : Right B (H*n) m := Matrix.of fun k j ↦
    Short.pad u (fun l ↦ Short.pad e (y l) j) k
  have ha (i k) : Ready S (A i k) :=
    Base.pad_ready u _ (fun l ↦ Base.pad_ready e _ (fun j ↦ hx j l) i) k
  have hd (k j) : Ready S (D k j) :=
    Base.pad_ready u _ (fun l ↦ Base.pad_ready e _ (hy l) j) k
  refine (hb.grid hs A D ha hd).read ?_
  rintro _ ⟨⟨i,j⟩,rfl⟩
  refine .inl ⟨(e i,e j),?_⟩
  simp only [A,D,Matrix.mul_apply,Matrix.of_apply]
  rw [Short.padded_dot]
  simp only [Short.pad,e.injective.extend_apply]

end SparseCounting.Wide
