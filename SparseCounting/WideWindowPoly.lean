import SparseCounting.WideWindowOrient

/-!
# Polynomial products in the three physical orientations

Each product has one term at every triple satisfying its sum equation.
A support-preserving triple of axis equivalences gives a renaming when
no two terms of a net have the same coordinate triple.
-/

noncomputable section
namespace SparseCounting.Wide.Net
open Window

abbrev points {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (p : X → Y → Z → Prop) :
    Net where
  X := X
  Y := Y
  Z := Z
  I := {a : X × Y × Z // p a.1 a.2.1 a.2.2}
  fx := inferInstance
  fy := inferInstance
  fz := inferInstance
  fi := by classical exact inferInstance
  x a := a.val.1
  y a := a.val.2.1
  z a := a.val.2.2

def equation (s : Shape) (x y z : ℕ) : Prop :=
  match s with
  | .X _ _ => y+z=x
  | .Y _ _ => x+z=y
  | .Z _ _ => x+y=z

abbrev poly (s : Shape) := points (fun (x : Fin (s.dim .X))
    (y : Fin (s.dim .Y)) (z : Fin (s.dim .Z)) => equation s x.val y.val z.val)

def Simple (T : Net) := ∀ i j : T.I, T.x i = T.x j → T.y i = T.y j → T.z i = T.z j → i = j
def Supports (T : Net) (a : T.X) (b : T.Y) (c : T.Z) :=
  ∃ i : T.I, T.x i = a ∧ T.y i = b ∧ T.z i = c

variable {T U : Net}

def Rename.of_support (ht : T.Simple) (hu : U.Simple)
    (x : T.X ≃ U.X) (y : T.Y ≃ U.Y) (z : T.Z ≃ U.Z)
    (hs : ∀ a b c, T.Supports a b c ↔ U.Supports (x a) (y b) (z c)) :
    Rename T U := by
  have h (i : T.I) := (hs _ _ _).mp (show T.Supports (T.x i) (T.y i) (T.z i) from
    ⟨i,rfl,rfl,rfl⟩)
  choose f h₁ h₂ h₃ using h
  have hi : Function.Injective f := by
    intro i j he
    apply ht
    · exact x.injective (by rw [← h₁,← h₁,he])
    · exact y.injective (by rw [← h₂,← h₂,he])
    · exact z.injective (by rw [← h₃,← h₃,he])
  have hj : Function.Surjective f := by
    intro j
    obtain ⟨a,ha⟩ := x.surjective (U.x j)
    obtain ⟨b,hb⟩ := y.surjective (U.y j)
    obtain ⟨c,hc⟩ := z.surjective (U.z j)
    obtain ⟨i,hx,hy,hz⟩ := (hs a b c).mpr ⟨j,ha.symm,hb.symm,hc.symm⟩
    exact ⟨i,hu _ _ (by rw [h₁,hx,ha]) (by rw [h₂,hy,hb]) (by rw [h₃,hz,hc])⟩
  exact ⟨x,y,z,Equiv.ofBijective f ⟨hi,hj⟩,h₁,h₂,h₃⟩

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem points_simple (p : X → Y → Z → Prop) : (points p).Simple := by
  intro i j hx hy hz
  exact Subtype.ext (Prod.ext hx (Prod.ext hy hz))

theorem points_support (p : X → Y → Z → Prop) (x : X) (y : Y) (z : Z) :
    (points p).Supports x y z ↔ p x y z := by
  constructor
  · rintro ⟨⟨⟨a,b,c⟩,hp⟩,rfl,rfl,rfl⟩
    exact hp
  · exact fun h => ⟨⟨(x,y,z),h⟩,rfl,rfl,rfl⟩

theorem Simple.swapXY (h : T.Simple) : T.swapXY.Simple :=
  fun i j hx hy hz => h i j hy hx hz
theorem Simple.swapYZ (h : T.Simple) : T.swapYZ.Simple :=
  fun i j hx hy hz => h i j hx hz hy

theorem Simple.orient (h : T.Simple) (o : Orientation) : (Net.orient o T).Simple := by
  cases o with
  | xyz => exact h
  | xzy => exact h.swapYZ
  | yxz => exact h.swapXY
  | yzx => exact h.swapYZ.swapXY
  | zxy => exact h.swapXY.swapYZ
  | zyx => exact h.swapXY.swapYZ.swapXY

theorem supports_swapXY (T : Net) (y : T.Y) (x : T.X) (z : T.Z) :
    T.swapXY.Supports y x z ↔ T.Supports x y z := by
  exact exists_congr fun _ => and_left_comm

theorem supports_swapYZ (T : Net) (x : T.X) (z : T.Z) (y : T.Y) :
    T.swapYZ.Supports x z y ↔ T.Supports x y z := by
  exact exists_congr fun _ => and_congr_right fun _ => and_comm

end SparseCounting.Wide.Net
