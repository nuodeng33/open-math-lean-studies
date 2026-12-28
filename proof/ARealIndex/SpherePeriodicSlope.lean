module

public import ARealIndex.SphereArc

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric
noncomputable section
variable (d : Input ℝ)

theorem point_eq_exp (a b : ℝ) (h : circlePoint a=circlePoint b) : Circle.exp a=Circle.exp b := by
  apply Circle.ext
  apply Complex.ext
  · simpa [Circle.coe_exp,Complex.exp_ofReal_mul_I_re,circlePoint] using congrArg Prod.fst h
  · simpa [Circle.coe_exp,Complex.exp_ofReal_mul_I_im,circlePoint] using congrArg Prod.snd h

theorem radial_slope_periodic (sg z : ℝ) :
    Function.Periodic (fun θ => dx (radial (sphereF d sg)) θ z) (2*Real.pi) := by
  intro θ
  dsimp only
  unfold dx
  rw [←deriv_comp_add_const]
  exact congrArg (fun g : ℝ → ℝ => deriv g θ) (funext (radial_periodic d sg z))

theorem derivatives_of_same_point (sg z a b : ℝ) (h : circlePoint a=circlePoint b) :
    dx (radial (sphereF d sg)) a z=dx (radial (sphereF d sg)) b z ∧
    dx (sphereF d sg) a z=dx (sphereF d sg) b z := by
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp (point_eq_exp a b h)
  rw [hk]
  exact ⟨(radial_slope_periodic d sg z).int_mul k b,(tangent_periodic d sg z).int_mul k b⟩

end
end MultiplicationBudget.ARealIndex.Sphere
