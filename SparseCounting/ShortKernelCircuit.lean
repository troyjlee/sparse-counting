import SparseCounting.ShortTransforms

/-!
# Gate count for the truncated product

Use the two forward transforms, convolve corresponding signals, and
apply the output transform. Reading the last coefficient is free.
-/

noncomputable section
namespace SparseCounting.Short.Circuit

variable {X R : Type*} [CommRing R] {d m : ℕ} {S : Set (X → R)}

theorem ready_coeff {f : X → R} (hf : Ready S f) (t : Fin (d+1)) :
    Ready S (fun x ↦ takeCoeffs d (Polynomial.C (f x)) t) := by
  by_cases h : t.val = 0
  · simpa only [takeCoeffs,Polynomial.coeff_C,h,↓reduceIte] using hf
  · simp only [takeCoeffs,Polynomial.coeff_C,h,↓reduceIte]
    exact Ready.const _

theorem pointwise (u v : X → Word m Out → Front R d) :
    Builds (signals u ∪ signals v)
      (signals (fun x p ↦ convolution (u x p) (v x p)))
      ((Fintype.card Out)^m * perOp d) := by
  refine (build_signals _ (n := 2*(d+1)) ?_).weaken ?_
  · intro p t
    apply convolution_gate (a := fun x ↦ u x p) (b := fun x ↦ v x p)
    · exact fun j ↦ Or.inl (Or.inl (in_signals u p j))
    · exact fun j ↦ Or.inl (Or.inr (in_signals v p j))
  · rw [Fintype.card_fun,Fintype.card_fin,perOp]
    exact le_of_eq (by ring)

theorem kernel (A B : X → Buffer R m) (ha : ∀ i, Ready S (fun x ↦ A x i))
    (hb : ∀ i, Ready S (fun x ↦ B x i)) :
    Builds S (Set.range (fun z : Word m Out ↦ fun x ↦ prefixProduct (A x) (B x) z))
      (arithmetic m * perOp (4*m)) := by
  let d := 4*m
  let u (x : X) := mapCoeffs (left R) d m (fun a ↦ takeCoeffs d (Polynomial.C (A x a)))
  let v (x : X) := mapCoeffs (right R) d m (fun a ↦ takeCoeffs d (Polynomial.C (B x a)))
  let w (x : X) (p : Word m Out) := convolution (u x p) (v x p)
  have hu := transform (left R) (fun x a ↦ takeCoeffs d (Polynomial.C (A x a)))
    (fun a t ↦ ready_coeff (ha a) t)
  have hv := transform (right R) (fun x a ↦ takeCoeffs d (Polynomial.C (B x a)))
    (fun a t ↦ ready_coeff (hb a) t)
  have hz := transform (S := signals w) (post R) w (fun p t ↦ Or.inl (in_signals w p t))
  refine ((((hu.join hv).chain (pointwise u v)).chain hz).read ?_).weaken ?_
  · rintro _ ⟨z,rfl⟩
    exact Or.inl (in_signals (fun x ↦ mapCoeffs (post R) d m (w x)) z (Fin.last d))
  · unfold arithmetic d
    exact le_of_eq (by ring)

end SparseCounting.Short.Circuit
