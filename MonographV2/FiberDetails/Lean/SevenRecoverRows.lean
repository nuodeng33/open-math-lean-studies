import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The two residuals in the open finite chart, with exact row operations. -/
namespace Chapter10.SevenEquality
noncomputable section
set_option maxHeartbeats 1500000

theorem recovery_rows (p a b c d e u v h : ℝ) (hp : 0 < p) (ha : a ≠ 0)
    (hu : u ≠ 0) (hh : h ≠ 0) :
    let D := (a*b-2*p*e)/(2*h)
    let F := p*c+u*D
    let z := F/(p*a)
    let r := D-p^2*z^2
    let s := d-b*z+v*p*z^2
    let A := F^2-a^2*D
    let B := v*c-u*d-z*(v*a-u*b)
    Matrix.det !![1/a,0,-u/(a*h); 0,1,0; 0,0,-p/h] = -p/(a*h) ∧
    A = -(a^2) * r ∧ B = -u * (s + (v/p)*r) ∧
    ((A=0 ∧ B=0) ↔ r=0 ∧ s=0) ∧
    ((A=0 ∧ B=0) ↔ c = a*z-u*p*z^2 ∧ d = b*z-v*p*z^2 ∧ e = a*b/(2*p)-h*p*z^2) := by
  intro D F z r s A B
  have dz : p*a*z=F := mul_div_cancel₀ _ (mul_ne_zero hp.ne' ha)
  have de : 2*h*D=a*b-2*p*e := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hh)
  have ar : A = -(a^2)*r := by
    unfold A r
    rw [← dz]
    ring
  have cp : p*(c-a*z+u*p*z^2) = -u*r := by
    unfold r
    unfold F at dz
    linear_combination -dz
  have ep : p*(e+h*p*z^2) = a*b/2 - h*r := by
    unfold r
    linear_combination de/2
  have be : B = -u*(s+(v/p)*r) := by
    apply mul_left_cancel₀ hp.ne'
    unfold B s
    field_simp
    linear_combination v*cp
  have vanish : (A=0 ∧ B=0) ↔ r=0 ∧ s=0 := by
    rw [ar,be]
    simp only [mul_eq_zero,neg_eq_zero,ha,hu,pow_eq_zero_iff (by decide : 2 ≠ 0),
      false_or]
    constructor
    · rintro ⟨hr,hs⟩
      exact ⟨hr,by simpa [hr] using hs⟩
    rintro ⟨hr,hs⟩
    exact ⟨hr,by simp [hr,hs]⟩
  refine ⟨?_,ar,be,vanish,vanish.trans ?_⟩
  · simp [Matrix.det_fin_three]
    field_simp
  constructor
  · rintro ⟨hr,hs⟩
    rw [hr] at cp ep
    refine ⟨?_,?_,?_⟩
    · apply mul_left_cancel₀ hp.ne'
      linear_combination cp
    · unfold s at hs
      linear_combination hs
    · apply mul_left_cancel₀ hp.ne'
      field_simp
      linear_combination 2*ep
  · rintro ⟨hc,hd,_⟩
    have hr : -u*r=0 := by rw [←cp,hc];ring
    exact ⟨(mul_eq_zero.mp hr).resolve_left (neg_ne_zero.mpr hu),by unfold s;rw [hd];ring⟩

#print axioms recovery_rows
end
end Chapter10.SevenEquality
