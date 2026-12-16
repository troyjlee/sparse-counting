import SparseCounting.WideWindowReach

/-!
# Simultaneous construction in the three result orientations

Every increment leaves one tree unchanged and builds the other
two from the old trees. `Frontier.score_X`, `score_Y`, `score_Z`
verify the full rationally weighted tree model against the three
real recurrences, including all axis orders.
-/

noncomputable section
namespace SparseCounting.Wide.Window

structure Frontier (x y z : ℕ) where
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  X : Tree (.X y z)
  Y : Tree (.Y x z)
  Z : Tree (.Z x y)

namespace Frontier

def initial : Frontier 1 1 2 :=
  ⟨by decide,by decide,by decide,.leafX,.leafY,.leafZ⟩

variable {x y z : ℕ} (f : Frontier x y z)

def score : Score.Triple := ⟨f.X.score,f.Y.score,f.Z.score⟩

def incX : Frontier (x+1) y z :=
  ⟨Nat.succ_pos _,f.hy,f.hz,f.X,
    .fork ⟨.zxy,z,x,y,f.hz,f.hx,f.hy⟩ f.Y f.X,
    .fork ⟨.yxz,y,x,z,f.hy,f.hx,f.hz⟩ f.Z f.X⟩

def incY : Frontier x (y+1) z :=
  ⟨f.hx,Nat.succ_pos _,f.hz,
    .fork ⟨.zyx,z,y,x,f.hz,f.hy,f.hx⟩ f.X f.Y,
    f.Y,
    .fork ⟨.xyz,x,y,z,f.hx,f.hy,f.hz⟩ f.Z f.Y⟩

def incZ : Frontier x y (z+1) :=
  ⟨f.hx,f.hy,Nat.succ_pos _,
    .fork ⟨.yzx,y,z,x,f.hy,f.hz,f.hx⟩ f.X f.Z,
    .fork ⟨.xzy,x,z,y,f.hx,f.hz,f.hy⟩ f.Y f.Z,
    f.Z⟩

theorem score_X :
    f.incX.score = Score.incX ((x:ℝ)+y+z-1) x y z f.score := by
  let d : Step := ⟨.zxy,z,x,y,f.hz,f.hx,f.hy⟩
  let e : Step := ⟨.yxz,y,x,z,f.hy,f.hx,f.hz⟩
  have hx := f.hx
  have hz := f.hz
  have hd : d.c = x+y+z-1 := by simp [d,Step.c,copies]; omega
  have he : e.c = x+y+z-1 := by simp [e,Step.c,copies]; omega
  change Score.Triple.mk f.X.score (d.nextScore f.Y.score f.X.score)
    (e.nextScore f.Z.score f.X.score) = _
  rw [d.next_output rfl,e.next_input (by intro h; cases h),hd,he]
  change Score.Triple.mk _ _ (Score.input _ (↑(x+y-1 : ℕ)) z _ _) = _
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  rfl

theorem score_Y :
    f.incY.score = Score.incY ((x:ℝ)+y+z-1) x y z f.score := by
  let d : Step := ⟨.zyx,z,y,x,f.hz,f.hy,f.hx⟩
  let e : Step := ⟨.xyz,x,y,z,f.hx,f.hy,f.hz⟩
  have hx := f.hx
  have hz := f.hz
  have hd : d.c = x+y+z-1 := by simp [d,Step.c,copies]; omega
  have he : e.c = x+y+z-1 := by simp [e,Step.c,copies]; omega
  change Score.Triple.mk (d.nextScore f.X.score f.Y.score) f.Y.score
    (e.nextScore f.Z.score f.Y.score) = _
  rw [d.next_output rfl,e.next_input (by intro h; cases h),hd,he]
  change Score.Triple.mk _ _ (Score.input _ (↑(x+y-1 : ℕ)) z _ _) = _
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  rfl

theorem score_Z :
    f.incZ.score = Score.incZ ((x:ℝ)+y+z-1) x y z f.score := by
  let d : Step := ⟨.yzx,y,z,x,f.hy,f.hz,f.hx⟩
  let e : Step := ⟨.xzy,x,z,y,f.hx,f.hz,f.hy⟩
  have hx := f.hx
  have hz := f.hz
  have hd : d.c = x+y+z-1 := by simp [d,Step.c,copies]; omega
  have he : e.c = x+y+z-1 := by simp [e,Step.c,copies]; omega
  change Score.Triple.mk (d.nextScore f.X.score f.Z.score)
    (e.nextScore f.Y.score f.Z.score) f.Z.score = _
  rw [d.next_input (by intro h; cases h),e.next_input (by intro h; cases h),hd,he]
  change Score.Triple.mk (Score.input _ z (↑(x+y-1 : ℕ)) _ _)
    (Score.input _ z (↑(x+y-1 : ℕ)) _ _) _ = _
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  rfl

end Frontier
end SparseCounting.Wide.Window
