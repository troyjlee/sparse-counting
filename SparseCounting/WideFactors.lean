import SparseCounting.WideLeaves
import SparseCounting.WideWindowCounts
import SparseCounting.WideWindowNodeTree
import SparseCounting.WideMatrix

/-!
# Combining the finite factors of the integral tree reduction

All products here are over the actual nodes, with one separate factor
for each occurrence. The score and entropy calculations count the same
multiplicities as the tensor identities.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide
open Net

namespace Net
variable {R : Type*} [CommRing R] {r a : R} {s t : Kind} {P : ℕ}

theorem power_rel (h : (rules r).Rel s t a P) (M : ℕ) :
    (rules r).Rel (s^M) (t^M) (a^M) (M*P) := by
  simpa only [prod_const,card_univ,Fintype.card_fin,sum_const,smul_eq_mul] using
    (rules r).prod (fun _ : Fin M ↦ h)

end Net

namespace Window.Tree
variable {s : Shape} (t : Tree s)

def required (M u q : ℕ) (v : t.Node) :=
  (D (Fintype.card (t.Copies M u q v))).kind *
    (B (t.step v).shared ((t.step v).c ^ t.m M v)).kind

def produced (M u : ℕ) (v : t.Node) :=
  (D (t.h M v)).kind * (B (t.step v).shared (t.volume M u v)).kind

theorem all_required (M u q : ℕ) :
    (D (s.dim .Z)).kind^M * ∏ v, t.required M u q v =
    (D (t.L M u q)).kind * (mm (t.share M .Y) (t.Ez M) (t.share M .X)).kind := by
  unfold required
  rw [prod_mul_distrib,D_pow,← D_prod,B_all,← mul_assoc,← D_mul,t.total_copies]
  rfl

theorem all_produced (M u : ℕ) :
    (∏ l : t.Leaf, (Net.poly (t.leafShape l)).kind ^ t.leafM M l) *
      ∏ v, t.produced M u v =
    (D (t.H M)).kind * (mm (t.edge M u .X .Y) (t.W M u) (t.edge M u .Y .X)).kind := by
  unfold produced
  rw [prod_mul_distrib,← D_prod,B_all,Net.leaves,mul_left_comm,mm_mul,one_mul]
  rfl

def digitCount (M u : ℕ) : Factors ℕ :=
  fun _ m n ↦ Digits.κ M u (Fintype.card (TypeCount.Word m n))

def lanes (M u : ℕ) (e : Step) := M^(if e.shared = .Z then u-1 else u+1)

def demands (M u q : ℕ) : Factors Kind := fun e m n ↦
  (D (Fintype.card (Step.Copies q (digitCount M u e m n) (Digits.B M u) (lanes M u e)))).kind *
    (B e.shared (e.c^m)).kind

def yields (M u : ℕ) : Factors Kind := fun e m n ↦
  (D (Fintype.card (TypeCount.Word m n))).kind *
    (B e.shared (lanes M u e ^ digitCount M u e m n)).kind

variable {R : Type*} [CommRing R]

def AtNode (M u q : ℕ) (r : R) (v : t.Node) :=
  (rules r).Rel ((Net.poly (t.step v).parent).kind ^ t.m M v * t.required M u q v)
    ((∏ i : (t.step v).Index, (Net.poly ((t.step v).child i)).kind ^ t.childM M v i) *
      t.produced M u v) ((q : R)^(t.digits M u v+2)) (q^8)

theorem assemble {M u q : ℕ} (r : R)
    (root : (rules r).Rel (D (s.dim .Z)).kind (Net.poly s).kind (q : R) (q^8))
    (step : ∀ v, t.AtNode M u q r v) :
    (rules r).Rel ((D (t.L M u q)).kind * (mm (t.share M .Y) (t.Ez M) (t.share M .X)).kind)
      ((D (t.H M)).kind * (mm (t.edge M u .X .Y) (t.W M u) (t.edge M u .Y .X)).kind)
      ((q : R)^(t.e1 M u)) ((M+Fintype.card t.Node)*q^8) := by
  have hf : (rules r).Rel
      ((Net.poly s).kind^M * ∏ v, t.required M u q v)
      ((∏ l : t.Leaf, (Net.poly (t.leafShape l)).kind ^ t.leafM M l) * ∏ v, t.produced M u v)
      (∏ v : t.Node, (q : R)^(t.digits M u v+2))
      (∑ _v : t.Node, q^8) :=
    compose_counts (rules r) (fun a i ↦ (Net.poly a).kind^i) (demands M u q) (yields M u)
      (fun e m n ↦ (q : R)^(digitCount M u e m n+2)) (fun _ _ _ ↦ q^8) t M step
  have h := (rules r).trans ((rules r).keep (power_rel root M) _) hf
  rw [all_required,all_produced,t.total_scale,sum_const,card_univ,smul_eq_mul,← add_mul] at h
  exact h

end Window.Tree
end SparseCounting.Wide
