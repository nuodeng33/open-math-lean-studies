module

public import StructureCompetition.BinaryMode.CubeFamily

/-! An analytic feasible path with exactly the claimed trace gain. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

private theorem cube_scalar (u v t x y : ℝ) :
    (u/Real.sqrt (1+t^2)*x + t*v/Real.sqrt (1+t^2)*y)^2 ≤ (u*x)^2+(v*y)^2 := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_pow,
    Real.sq_sqrt (by positivity),div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (t*u*x-v*y)]

theorem cube_curve_product {t : ℝ} (ht : |t|≤1) (x y : Vec 2) :
    ‖cubeCurve t (x ⊗ₜ[ℝ] y)‖^2 ≤ ‖x‖^2*‖y‖^2 := by
  have h := abs_le.mp ht
  have h₁ : 0≤1+t := by linarith
  have h₂ : 0≤1-t := by linarith
  rw [cubeCurve,cube_family_sq,binary_sq,binary_sq]
  refine (div_le_div_of_nonneg_right (add_le_add_right (cube_scalar _ _ _ _ _) _) (by norm_num)).trans ?_
  rw [mul_pow,mul_pow (Real.sqrt (1-t)),mul_pow (Real.sqrt (1+t)),
    Real.sq_sqrt h₁,Real.sq_sqrt h₂]
  linarith only [mul_nonneg h₂ (sq_nonneg (x 0*y 1+x 1*y 0))]

theorem cube_curve_feasible {t : ℝ} (ht : |t|≤1) : Feasible (cubeCurve t) := by
  apply (spectral_le_iff (by decide) _ _).mpr
  intro x hx y hy
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  exact (cube_curve_product ht x y).trans_eq (by rw [hx,hy,one_pow,one_mul])

theorem cube_witness :
    cubeCurve 0=diagonal ∧ AnalyticAt ℝ cubeCurve 0 ∧
    ∀ t : ℝ, |t|≤1 → Feasible (cubeCurve t) ∧
      energy (cubeCurve t)=2+2*t^3/(1+t^2) :=
  ⟨cube_curve_zero,cube_curve_analytic,fun _ h => ⟨cube_curve_feasible h,cube_curve_energy h⟩⟩

end
end StructureCompetition.BinaryMode
