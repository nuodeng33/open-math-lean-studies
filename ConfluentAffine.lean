module

public import ConfluentPivotValue
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Exact affine pivots, not just infinitesimal calculations. They apply
to any increment and show that changing a higher coefficient leaves
the lower characteristic equation unchanged. -/
open Matrix Polynomial

namespace IE28
noncomputable section

theorem affine_of_constant_derivative (F : ℝ → ℝ) (v : ℝ)
    (h : ∀ x, HasDerivAt F v x) (x : ℝ) :
    F x = F 0 + v*x := by
  let L : ℝ → ℝ := fun y => F y - v*y
  have hL (y : ℝ) : HasDerivAt L 0 y := by
    have h' : HasDerivAt (fun z : ℝ => v*z) v y := by
      simpa using (hasDerivAt_id y).const_mul v
    have hEq : F - (fun z : ℝ => v*z) = L := by
      funext z
      rw [Pi.sub_apply]
    rw [← hEq]
    simpa only [sub_self] using (h y).sub h'
  have H := is_const_of_deriv_eq_zero (fun y => (hL y).differentiableAt)
    (fun y => (hL y).deriv) x 0
  change F x - v*x = F 0 - v*0 at H
  linarith only [H]

theorem one_coordinate_translation {m : ℕ} (p : Fin m → ℝ) (l : Fin m) (s x : ℝ) :
    (p+Pi.single l s) + Pi.single l (x-s) = p+Pi.single l x := by
  funext i
  by_cases hi : i = l
  · subst i
    simp only [Pi.add_apply,Pi.single_eq_same]
    ring
  · simp only [Pi.add_apply,Pi.single_eq_of_ne hi,add_zero]

theorem confluent_pivot_affine {n : ℕ} (p : Fin (n+1) → ℝ) (t : ℝ) (hp : p 0 = 1)
    (l : Fin (n+1)) (hl : 0 < l.val) (s : ℝ) :
    plusCoefficient (confluentOrdered (p+Pi.single l s) t) l.val =
      plusCoefficient (confluentOrdered p t) l.val +
        ((-1 : ℝ)^(l.val-1) * (l.val.factorial * (n+1).choose (l.val+1) : ℕ))*s := by
  let F : ℝ → ℝ := fun x => plusCoefficient (confluentOrdered (p+Pi.single l x) t) l.val
  let v : ℝ := (-1 : ℝ)^(l.val-1) * (l.val.factorial * (n+1).choose (l.val+1) : ℕ)
  have hv0 : (0 : Fin (n+1)) ≠ l := fun h => (Nat.ne_of_gt hl) (by rw [← h]; rfl)
  have H (x : ℝ) : HasDerivAt F v x := by
    have hx : (p+(Pi.single l x : Fin (n+1) → ℝ)) 0 = 1 := by simp [Pi.add_apply,Pi.single_eq_of_ne hv0,hp]
    have h := confluent_pivot_derivative (p+Pi.single l x) t hx l hl
    have H := h.comp_of_eq x ((hasDerivAt_id x).sub_const x) (sub_self x).symm
    simpa only [F,v, Function.comp_def, id_eq, one_coordinate_translation, sub_zero, mul_one] using H
  simpa [F,v] using affine_of_constant_derivative F v H s

theorem confluent_higher_affine {n : ℕ} (p : Fin (n+1) → ℝ) (t : ℝ)
    (l : Fin (n+1)) (q : ℕ) (hl : q+1 < l.val) (s : ℝ) :
    plusCoefficient (confluentOrdered (p+Pi.single l s) t) (q+1) =
      plusCoefficient (confluentOrdered p t) (q+1) := by
  let F : ℝ → ℝ := fun x => plusCoefficient (confluentOrdered (p+Pi.single l x) t) (q+1)
  have H (x : ℝ) : HasDerivAt F 0 x := by
    have h := confluent_higher_derivative_zero (p+Pi.single l x) t l q hl
    have H := h.comp_of_eq x ((hasDerivAt_id x).sub_const x) (sub_self x).symm
    simpa only [F, Function.comp_def, id_eq, one_coordinate_translation, sub_zero, zero_mul] using H
  simpa [F] using affine_of_constant_derivative F 0 H s

#print axioms IE28.confluent_pivot_affine
#print axioms IE28.confluent_higher_affine

end
end IE28
