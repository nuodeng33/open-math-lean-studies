module

public import LogRank.SignResiduals

/-!
A finite real form of Grothendieck rounding. The numerical
constant is deliberately coarse. The conclusion is a positive
rectangle bound suitable for repeated entrywise multiplication.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SignTest

open Finset LogRank.Positive

variable {X Y I : Type} [Fintype I] {Z w U V : X → Y → ℝ} {B : ℝ}

theorem break_score (a : I → X → ℝ) (b : I → Y → ℝ)
    (he : ∀ x y, (Fintype.card I:ℝ)*(4*Z x y) =
      4*(∑ j, a j x*b j y) + (Fintype.card I:ℝ)*(U x y+V x y))
    (S : Finset X) (T : Finset Y) :
    (Fintype.card I:ℝ)*(4*score w Z S T) =
      4*(∑ j, score w (fun x y => a j x*b j y) S T) +
      (Fintype.card I:ℝ)*(score w U S T+score w V S T) := by
  let u := fun i x y => a i x * b i y
  have hh : (fun x y => (Fintype.card I:ℝ)*(4*(Z*w) x y)) =
      (fun x y => 4*(∑ i, u i*w) x y) +
      (fun x y => (Fintype.card I:ℝ)*(U*w+V*w) x y) := by
    funext x y
    simp only [Pi.add_apply,Pi.mul_apply,Finset.sum_apply,u]
    rw [← sum_mul]
    simpa only [add_mul,mul_assoc] using congrArg (· * w x y) (he x y)
  unfold score
  rw [← Coupling.box_scale (Z*w) 4,← Coupling.box_scale,hh,box_add,Coupling.box_scale,Coupling.box_scale,box_sum,box_add]

theorem residual_estimate (h : Feasible Z) (hB : 0 ≤ B) (hw : ∀ S T, box w S T ≤ B)
    (S : Finset X) (T : Finset Y) :
    4*score w Z S T ≤ 4*(64*(4*B-box w S T)) + 2*sSup (objectives w S T) := by
  obtain ⟨J,_,_,a,b,U,V,ha,hb,hU,hV,he⟩ := h.split
  have hn : 0 < (Fintype.card J:ℝ) := by positivity
  have ha' := sum_le_sum (s := univ) fun i _ => scalar hB hw (a i) (b i) (ha i) (hb i) S T
  rw [sum_const,card_univ,nsmul_eq_mul] at ha'
  apply le_of_mul_le_mul_left _ hn
  rw [break_score a b he]
  have ht := add_le_add (test_le (w := w) (S := S) (T := T) hU) (test_le (w := w) (S := S) (T := T) hV)
  linarith only [ha',mul_le_mul_of_nonneg_left ht hn.le]

end LogRank.SignTest
