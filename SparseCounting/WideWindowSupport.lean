import SparseCounting.WideWindowFactors
import SparseCounting.WideProduct

/-!
# Supports under tensor products, copies, and shared axes
-/

noncomputable section
namespace SparseCounting.Wide.Net

variable {T U : Net} {J : Type} [Fintype J]

theorem Simple.prod (ht : T.Simple) (hu : U.Simple) : (T.prod U).Simple := by
  intro i j hx hy hz
  exact Prod.ext (ht _ _ (Prod.mk.inj hx).1 (Prod.mk.inj hy).1 (Prod.mk.inj hz).1)
    (hu _ _ (Prod.mk.inj hx).2 (Prod.mk.inj hy).2 (Prod.mk.inj hz).2)

theorem supports_prod (T U : Net) (x : (T.prod U).X) (y : (T.prod U).Y)
    (z : (T.prod U).Z) :
    (T.prod U).Supports x y z ↔ T.Supports x.1 y.1 z.1 ∧ U.Supports x.2 y.2 z.2 := by
  constructor
  · rintro ⟨⟨i,j⟩,rfl,rfl,rfl⟩
    exact ⟨⟨i,rfl,rfl,rfl⟩,⟨j,rfl,rfl,rfl⟩⟩
  · rintro ⟨⟨i,hi,hj,hk⟩,⟨j,h₁,h₂,h₃⟩⟩
    exact ⟨(i,j),Prod.ext hi h₁,Prod.ext hj h₂,Prod.ext hk h₃⟩

theorem simple_pi {f : J → Net} (h : ∀ j, (f j).Simple) : (pi f).Simple := by
  intro i j hx hy hz
  exact funext fun a => h a _ _ (congrFun hx a) (congrFun hy a) (congrFun hz a)

theorem supports_pi (f : J → Net) (x : (pi f).X) (y : (pi f).Y) (z : (pi f).Z) :
    (pi f).Supports x y z ↔ ∀ j, (f j).Supports (x j) (y j) (z j) := by
  constructor
  · rintro ⟨i,rfl,rfl,rfl⟩
    exact fun j => ⟨i j,rfl,rfl,rfl⟩
  · intro h
    unfold Supports at h
    choose i hx hy hz using h
    exact ⟨i,funext hx,funext hy,funext hz⟩

theorem simple_diag (J : Type) [Fintype J] : (diag J).Simple := fun _ _ h _ _ => h

theorem supports_diag (x y z : J) : (diag J).Supports x y z ↔ x=y ∧ y=z := by
  constructor
  · rintro ⟨i,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨x,rfl,rfl,rfl⟩

theorem simple_spare (J : Type) [Fintype J] : (spare J).Simple := fun _ _ _ h _ => h

theorem supports_spare (x : Unit) (y z : J) : (spare J).Supports x y z ↔ y=z := by
  constructor
  · rintro ⟨i,_,rfl,rfl⟩
    rfl
  · rintro rfl
    exact ⟨y,rfl,rfl,rfl⟩

end SparseCounting.Wide.Net
