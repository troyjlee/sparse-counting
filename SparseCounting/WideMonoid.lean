import SparseCounting.WideProduct
import SparseCounting.WideWindowRules

/-!
# Tensor restriction on the quotient by renamings
-/

noncomputable section
namespace SparseCounting.Wide.Net
open Cyclo
variable {R : Type*} [CommRing R] {T U V W : Net} {r g h : R} {P Q : ℕ}

theorem perm_cost {I J : Type} [Fintype I] [Fintype J] (r : R) (e : I ≃ J) :
    BiCost r (fun i j ↦ unit j (e i)) (Fintype.card I * 0) := by
  classical
  rw [mul_zero]
  convert (BiCost.identity r J).reindex e.toEmbedding (Function.Embedding.refl J) using 1
  funext i j
  by_cases h : e i = j <;> simp [unit,h]

def Rename.free (f : Rename T U) (r : R) : Map r T U 1 0 where
  A i j := unit j (f.x i)
  B i j := unit j (f.y i)
  D i j := unit j (f.z i)
  eqn i j k := by
    rw [one_mul]
    unfold sub coeff eval
    apply Fintype.sum_equiv f.i
    intro a
    rw [f.hx,f.hy,f.hz]
  cx := perm_cost r f.x
  cy := perm_cost r f.y
  cz := perm_cost r f.z
  hx := (Fintype.card_congr f.x).ge
  hy := (Fintype.card_congr f.y).ge
  hz := (Fintype.card_congr f.z).ge

theorem exists_rename (h : T.kind = U.kind) : Nonempty (Rename T U) :=
  Quotient.exact (s := relabel) h

theorem exists_net (a : Kind) : ∃ T : Net, T.kind = a :=
  Quotient.inductionOn (s := relabel) a fun T ↦ ⟨T,rfl⟩

def relation (r : R) (a b : Kind) (g : R) (P : ℕ) : Prop :=
  ∃ T U : Net, T.kind = a ∧ U.kind = b ∧ Nonempty (Map r T U g P)

theorem relation_iff : relation r T.kind U.kind g P ↔ Nonempty (Map r T U g P) := by
  constructor
  · rintro ⟨A,D,ha,hd,⟨f⟩⟩
    obtain ⟨i⟩ := exists_rename ha
    obtain ⟨j⟩ := exists_rename hd
    have p := ((i.symm.free r).comp f).comp (j.free r)
    rw [one_mul,mul_one,zero_add,add_zero] at p
    exact ⟨p⟩
  · exact fun h ↦ ⟨T,U,rfl,rfl,h⟩

def rules (r : R) : Window.Rules Kind R where
  Rel := relation r
  refl a := by
    obtain ⟨T,rfl⟩ := exists_net a
    exact relation_iff.mpr ⟨(Rename.refl T).free r⟩
  tensor := by
    rintro _ _ _ _ _ _ _ _ ⟨T,U,rfl,rfl,⟨f⟩⟩ ⟨V,W,rfl,rfl,⟨l⟩⟩
    exact ⟨_,_,rfl,rfl,⟨f.prod l⟩⟩
  trans := by
    intro a b c g h P Q ha hb
    obtain ⟨T,rfl⟩ := exists_net a
    obtain ⟨U,rfl⟩ := exists_net b
    obtain ⟨V,rfl⟩ := exists_net c
    obtain ⟨f⟩ := relation_iff.mp ha
    obtain ⟨l⟩ := relation_iff.mp hb
    exact relation_iff.mpr ⟨f.comp l⟩

theorem rel_iff : (rules r).Rel T.kind U.kind g P ↔ Nonempty (Map r T U g P) :=
  relation_iff

theorem rel_weaken {a b : Kind} (h : (rules r).Rel a b g P) (hp : P ≤ Q) :
    (rules r).Rel a b g Q := by
  obtain ⟨T,U,hT,hU,⟨f⟩⟩ := h
  exact ⟨T,U,hT,hU,⟨f.weaken hp⟩⟩

end SparseCounting.Wide.Net
