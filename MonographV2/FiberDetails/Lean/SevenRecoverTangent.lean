import Mathlib.Analysis.Calculus.Deriv.Add
import SevenRecoverRows

/-! The exact row operations remain invertible on the linearized equations. -/
namespace Chapter10.SevenEquality
open Filter Topology
noncomputable section
set_option maxHeartbeats 1100000

theorem tangent_rows {a u v p r s : ℝ → ℝ} {dr ds : ℝ}
    (ha : DifferentiableAt ℝ a 0) (hu : DifferentiableAt ℝ u 0)
    (hv : DifferentiableAt ℝ v 0) (hp : DifferentiableAt ℝ p 0)
    (na : a 0 ≠ 0) (nu : u 0 ≠ 0) (np : p 0 ≠ 0)
    (rz : r 0=0) (sz : s 0=0)
    (hr : HasDerivAt r dr 0) (hs : HasDerivAt s ds 0) :
    (HasDerivAt (fun t => -(a t ^ 2) * r t) 0 0 ∧
      HasDerivAt (fun t => -u t * (s t + (v t/p t)*r t)) 0 0) ↔ dr=0 ∧ ds=0 := by
  have q : DifferentiableAt ℝ (fun t => -(a t^2)) 0 := by
    simp only [pow_two]
    exact (ha.mul ha).neg
  have y : HasDerivAt (fun t => -(a t ^ 2) * r t) (-(a 0 ^ 2)*dr) 0 := by
    have h := q.hasDerivAt.mul hr
    rw [rz,mul_zero,zero_add] at h
    exact h
  have z : HasDerivAt (fun t => -u t * (s t + (v t/p t)*r t))
      (-u 0 * (ds+(v 0/p 0)*dr)) 0 := by
    have h := hu.neg.hasDerivAt.mul (hs.add ((hv.div hp np).hasDerivAt.mul hr))
    simp only [Pi.add_apply,Pi.mul_apply,Pi.div_apply,Pi.neg_apply,rz,sz,mul_zero,zero_add] at h
    exact h
  constructor
  · rintro ⟨h,k⟩
    have eq := (mul_eq_zero.mp (y.unique h)).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 na))
    have eq' := (mul_eq_zero.mp (z.unique k)).resolve_left (neg_ne_zero.mpr nu)
    exact ⟨eq,by simpa [eq] using eq'⟩
  · rintro ⟨rfl,rfl⟩
    simp only [mul_zero,add_zero] at y z
    exact ⟨y,z⟩

#print axioms tangent_rows
end
end Chapter10.SevenEquality
