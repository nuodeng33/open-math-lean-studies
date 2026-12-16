import ShiftedPivot

/-! Actual finite coalescent Euler equations admit a solution for any
real target coefficients, with no sign or spectral existence assumption. -/
open Matrix Polynomial
open scoped BigOperators

namespace IE28
noncomputable section

theorem shiftedCollision_higher_derivative {n : ℕ} (g : Fin (n+1) → ℝ)
    (l : Fin (n+1)) (q : ℕ) (hl : q+1 < l.val) :
    HasDerivAt (fun s : ℝ => plusCoefficient (shiftedCollision (g+Pi.single l s)) (q+1)) 0 0 := by
  have hL := shiftedDirection_band (m := n+1) (q := l.val)
  have hD : upperBand (-(q : ℤ)) (shiftedDirection (n+1) l.val) := by
    intro i j h
    exact hL i j (by omega)
  have hT := upperBand_trace_zero (r := (1-(l.val:ℤ))+(q:ℤ)*1)
    (by omega) (upperBand_mul hL (upperBand_pow (shiftedCollision_band g) q))
  have H := hessenberg_pivot_directional q (shiftedCollision_band g) hD
  rw [hT,mul_zero] at H
  simpa only [shiftedCollision_add_direction] using H

open private IE28.affine_of_constant_derivative IE28.one_coordinate_translation from ConfluentAffine in
theorem shiftedCollision_pivot_affine {n : ℕ} (p : Fin (n+1) → ℝ) (hp : p 0 = 1)
    (l : Fin (n+1)) (hl : 0 < l.val) (s : ℝ) :
    plusCoefficient (shiftedCollision (p+Pi.single l s)) l.val =
      plusCoefficient (shiftedCollision p) l.val + confluentPivotScalar (n+1) l.val * s := by
  let F : ℝ → ℝ := fun x => plusCoefficient (shiftedCollision (p+Pi.single l x)) l.val
  let v := confluentPivotScalar (n+1) l.val
  have hv0 : (0 : Fin (n+1)) ≠ l := fun h => (Nat.ne_of_gt hl) (by rw [← h]; rfl)
  have H (x : ℝ) : HasDerivAt F v x := by
    have hx : (p+(Pi.single l x : Fin (n+1) → ℝ)) 0 = 1 := by simp [Pi.add_apply,Pi.single_eq_of_ne hv0,hp]
    have h := shiftedCollision_pivot_derivative (p+Pi.single l x) hx l hl
    have H := h.comp_of_eq x ((hasDerivAt_id x).sub_const x) (sub_self x).symm
    simpa only [F,v,confluentPivotScalar,Function.comp_def,IE28.one_coordinate_translation,
      sub_zero,mul_one] using H
  simpa [F,v] using IE28.affine_of_constant_derivative F v H s

open private IE28.affine_of_constant_derivative IE28.one_coordinate_translation from ConfluentAffine in
theorem shiftedCollision_higher_affine {n : ℕ} (p : Fin (n+1) → ℝ)
    (l : Fin (n+1)) (q : ℕ) (hl : q+1 < l.val) (s : ℝ) :
    plusCoefficient (shiftedCollision (p+Pi.single l s)) (q+1) =
      plusCoefficient (shiftedCollision p) (q+1) := by
  let F : ℝ → ℝ := fun x => plusCoefficient (shiftedCollision (p+Pi.single l x)) (q+1)
  have H (x : ℝ) : HasDerivAt F 0 x := by
    have h := shiftedCollision_higher_derivative (p+Pi.single l x) l q hl
    have H := h.comp_of_eq x ((hasDerivAt_id x).sub_const x) (sub_self x).symm
    simpa only [F,Function.comp_def,IE28.one_coordinate_translation,sub_zero,zero_mul] using H
  simpa [F] using IE28.affine_of_constant_derivative F 0 H s

private theorem shiftedCollision_partial_coefficients (n : ℕ) (F : ℕ → ℝ) (k : ℕ) (hk : k ≤ n) :
    ∃ p : Fin (n+1) → ℝ, p 0 = 1 ∧ ∀ j : Fin (n+1), 0 < j.val → j.val ≤ k →
      plusCoefficient (shiftedCollision p) j.val = F j.val := by
  induction k with
  | zero =>
    refine ⟨1,rfl,?_⟩
    intro j h₁ h₂
    omega
  | succ k ih =>
    obtain ⟨p,hp,hprev⟩ := ih (by omega)
    let l : Fin (n+1) := ⟨k+1, by omega⟩
    let e := plusCoefficient (shiftedCollision p) l.val
    let w := (F l.val-e) / confluentPivotScalar (n+1) l.val
    have h0 : (0 : Fin (n+1)) ≠ l := by
      intro H
      have h := congrArg Fin.val H
      change 0 = k+1 at h
      omega
    refine ⟨p+(Pi.single l w : Fin (n+1) → ℝ), by simp [hp,Pi.single_eq_of_ne h0], ?_⟩
    intro j hj hJ
    by_cases h : j = l
    · subst j
      rw [shiftedCollision_pivot_affine p hp l (Nat.succ_pos _) w]
      change e + confluentPivotScalar (n+1) l.val * ((F l.val-e)/confluentPivotScalar (n+1) l.val) = F l.val
      rw [mul_comm (confluentPivotScalar (n+1) l.val),
        div_mul_cancel₀ _ (confluentPivotScalar_ne_zero l.isLt)]
      ring
    · have hk' : j.val ≤ k := by
        have hne : j.val ≠ k+1 := fun he => h (Fin.ext he)
        omega
      have hh : j.val-1+1 < l.val := by change j.val-1+1 < k+1; omega
      have H := shiftedCollision_higher_affine p l (j.val-1) hh w
      rw [Nat.sub_add_cancel hj] at H
      rw [H]
      exact hprev j hj hk'

theorem shiftedCollision_all_coefficients (n : ℕ) (F : ℕ → ℝ) :
    ∃ p : Fin (n+1) → ℝ, p 0 = 1 ∧ ∀ j : Fin (n+1), 0 < j.val →
      plusCoefficient (shiftedCollision p) j.val = F j.val := by
  obtain ⟨p,hp,h⟩ := shiftedCollision_partial_coefficients n F n le_rfl
  exact ⟨p,hp,fun j hj => h j hj (Nat.le_of_lt_succ j.isLt)⟩

#print axioms IE28.shiftedCollision_all_coefficients

end
end IE28
