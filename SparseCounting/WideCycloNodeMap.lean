import SparseCounting.WideCycloNet

/-!
# A fully costed restriction for one window node

The sole arithmetic hypotheses are that the interpolation grid fits,
the two degrees are below the order, and the digit axes are nonempty.
No hypothesis is imposed on the characteristic of the base ring.
-/

noncomputable section
open Finset
namespace SparseCounting.Wide.Window.Step
open TypeCount Cyclo

variable (e : Step) (A : Type*) [CommRing A] {m q κ B T : ℕ} {n : e.Index → ℕ}

private theorem target_coeff (x : e.SharedCol m n) (y : e.InCol κ T m n) (z : e.OutCol κ T m n)
    [Decidable (e.nodeMatch x y z)] :
    (e.nodeTarget κ T m n).coeff A x y z = if e.nodeMatch x y z then 1 else 0 := by
  classical
  have hz (i : (e.nodeTarget κ T m n).I) (hne : i.val ≠ (x,y,z)) :
      (Net.unit x i.val.1 : A) * Net.unit y i.val.2.1 * Net.unit z i.val.2.2 = 0 := by
    unfold Net.unit
    split_ifs with h₁ h₂ h₃ <;> simp
    exact (hne (Prod.ext h₁ (Prod.ext h₂ h₃))).elim
  unfold Net.coeff Net.eval
  split
  next h =>
    let a : (e.nodeTarget κ T m n).I := ⟨(x,y,z), h⟩
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · change (Net.unit x x : A) * Net.unit y y * Net.unit z z = 1
      simp [Net.unit]
    · exact fun i _ hi ↦ hz i (fun he ↦ hi (Subtype.ext he))
  next h =>
    exact sum_eq_zero fun i _ ↦ hz i (fun he ↦ h (by
      have hh := i.property
      rw [he] at hh
      exact hh))

private theorem children_coeff (x : e.Xs n) (y : e.Inputs n) (z : e.Outputs n)
    [Decidable (∀ i : e.Index, ∀ j : Fin (n i),
      e.childMatch i (x ⟨i,j⟩) (y ⟨i,j⟩).val (z ⟨i,j⟩).val)] :
    e.children A x y z =
      if ∀ i : e.Index, ∀ j : Fin (n i),
        e.childMatch i (x ⟨i,j⟩) (y ⟨i,j⟩).val (z ⟨i,j⟩).val then 1 else 0 := by
  unfold children
  split
  next h =>
    refine prod_eq_one fun i _ ↦ prod_eq_one fun j _ ↦ ?_
    specialize h i j
    cases i <;> simp only [childMatch, childCoeff] at h ⊢ <;> rw [ite_eq_left h]
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    obtain ⟨j,hj⟩ := not_forall.mp hi
    refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) ?_)
    cases i <;> simp only [childMatch, childCoeff] at hj ⊢ <;> rw [ite_eq_right hj]

theorem node_eqn (hm : m < q) (label : Word m n ↪ (Fin κ → Fin B))
    (hgrid : B+T-1 ≤ q) (hdeg : κ*(B-1)^2 < q)
    (x : e.SharedCol m n) (y : e.InCol κ T m n) (z : e.OutCol κ T m n) :
    (e.nodeSource q κ B T m).sub (e.sharedLeg A label) (e.inLeg A label)
        (e.outLeg A (Nat.zero_lt_of_lt hm) label) x y z =
      (q : Ext A q)^(κ+2) * (e.nodeTarget κ T m n).coeff (Ext A q) x y z := by
  classical
  obtain ⟨i,x⟩ := x
  obtain ⟨⟨l,y⟩,j⟩ := y
  obtain ⟨⟨r,z⟩,k⟩ := z
  refine Eq.trans ?_ ((e.leg_sum A hm label hgrid hdeg i l r j k x y z).trans ?_)
  · unfold Net.sub Net.eval
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
  · rw [target_coeff, children_coeff]
    by_cases hd : i = l ∧ l = r ∧ j = k
    · rw [ite_eq_left hd]
      have h : e.nodeMatch (i,x) ((l,y),j) ((r,z),k) ↔
          ∀ a : e.Index, ∀ d : Fin (n a),
            e.childMatch a (x ⟨a,d⟩) (y ⟨a,d⟩).val (z ⟨a,d⟩).val :=
        ⟨fun h ↦ h.2, fun h ↦ ⟨hd,h⟩⟩
      rw [propext h]
      split <;> rfl
    · rw [ite_eq_right hd, ite_eq_right (show ¬e.nodeMatch (i,x) ((l,y),j) ((r,z),k)
        from fun h ↦ hd h.1), mul_zero]

private theorem labels_le (hB : 0 < B) (hT : 0 < T) (hq : 0 < q) :
    B^κ ≤ Fintype.card (Copies q κ B T) ∧ T^κ ≤ Fintype.card (Copies q κ B T) := by
  rw [copies_card]
  have h := Nat.le_mul_of_pos_left ((B+T-1)^κ) (pow_pos hq 2)
  exact ⟨(Nat.pow_le_pow_left (by omega) _).trans h, (Nat.pow_le_pow_left (by omega) _).trans h⟩

theorem shared_card (label : Word m n ↪ (Fin κ → Fin B)) (hB : 0 < B) (hT : 0 < T)
    (hq : 0 < q) : Fintype.card (e.SharedCol m n) ≤ Fintype.card (e.SharedRow q κ B T m) := by
  let f (x : e.SharedCol m n) := (label x.1, e.arrangeX x.1 x.2)
  have hf : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨l,y⟩ h
    obtain ⟨hi,hy⟩ := Prod.mk.inj h
    obtain rfl := label.injective hi
    exact Prod.ext rfl ((e.arrangeX i).injective hy)
  refine (Fintype.card_le_of_injective f hf).trans ?_
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (labels_le hB hT hq).1

theorem in_card (hB : 0 < B) (hT : 0 < T) (hq : 0 < q) :
    Fintype.card (e.InCol κ T m n) ≤ Fintype.card (e.InRow q κ B T m) := by
  have hh := Fintype.card_le_of_injective _ (e.inEmbedding m n).injective
  rw [Fintype.card_fun, e.inAlphabet, Fintype.card_fin] at hh
  unfold InCol InRow
  rw [Fintype.card_prod, Fintype.card_prod (α := Copies q κ B T), mul_comm,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_prod (α := Fin e.c)]
  simp only [Fintype.card_fin]
  exact Nat.mul_le_mul (labels_le hB hT hq).2 hh

theorem out_card (hB : 0 < B) (hT : 0 < T) (hq : 0 < q) :
    Fintype.card (e.OutCol κ T m n) ≤ Fintype.card (e.OutRow q κ B T m) := by
  have hh := Fintype.card_le_of_injective _ (e.outEmbedding m n).injective
  rw [Fintype.card_fun, e.outAlphabet, Fintype.card_fin] at hh
  unfold OutCol OutRow
  rw [Fintype.card_prod, Fintype.card_prod (α := Copies q κ B T), mul_comm,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_prod (α := Fin e.c)]
  simp only [Fintype.card_fin]
  exact Nat.mul_le_mul (labels_le hB hT hq).2 hh

def nodeMap (hm : m < q) (label : Word m n ↪ (Fin κ → Fin B))
    (hgrid : B+T-1 ≤ q) (hdeg : κ*(B-1)^2 < q) (hB : 0 < B) (hT : 0 < T) :
    Net.Map (zeta A q) (e.nodeSource q κ B T m) (e.nodeTarget κ T m n)
      ((q : Ext A q)^(κ+2)) (e.nodeFactor q κ (B+T-1) m) where
  A := e.sharedLeg A label
  B := e.inLeg A label
  D := e.outLeg A (Nat.zero_lt_of_lt hm) label
  eqn := e.node_eqn A hm label hgrid hdeg
  cx := e.sharedLeg_cost A label (Nat.zero_lt_of_lt hm) hT
  cy := e.inLeg_cost A label (Nat.zero_lt_of_lt hm) hB
  cz := e.outLeg_cost A label (Nat.zero_lt_of_lt hm) hgrid hB
  hx := e.shared_card label hB hT (Nat.zero_lt_of_lt hm)
  hy := e.in_card hB hT (Nat.zero_lt_of_lt hm)
  hz := e.out_card hB hT (Nat.zero_lt_of_lt hm)

end SparseCounting.Wide.Window.Step
