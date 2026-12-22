module

public import StructureCompetition.BinaryMode.CubicSharp

/-! The explicit two-row family from the cubic-order example, in the original output coordinates. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

def cubeFamily (a b c : ℝ) : Tensor 2 2 :=
  let e := standard 2 0
  let f := standard 2 1
  (a/2) • (pure e e (e+f) + pure f f (e+f)) +
    (b/2) • (pure e e (e-f) - pure f f (e-f)) +
    (c/2) • (pure e f (e-f) - pure f e (e-f))

theorem cube_family_apply (a b c : ℝ) (x y : Vec 2) :
    cubeFamily a b c (x ⊗ₜ[ℝ] y) =
      (a*(x 0*y 0+x 1*y 1)/2) • (standard 2 0+standard 2 1) +
      ((b*(x 0*y 0-x 1*y 1)+c*(x 0*y 1-x 1*y 0))/2) • (standard 2 0-standard 2 1) := by
  let e := standard 2 0
  let f := standard 2 1
  let z := x ⊗ₜ[ℝ] y
  change (a/2) • (pure e e (e+f) z + pure f f (e+f) z) +
    (b/2) • (pure e e (e-f) z - pure f f (e-f) z) +
    (c/2) • (pure e f (e-f) z - pure f e (e-f) z) = _
  simp only [z,pure_apply,TensorProduct.inner_tmul,e,f,standard,EuclideanSpace.basisFun_inner]
  module

theorem cube_family_sq (a b c : ℝ) (x y : Vec 2) :
    ‖cubeFamily a b c (x ⊗ₜ[ℝ] y)‖^2 =
      ((a*(x 0*y 0+x 1*y 1))^2 + (b*(x 0*y 0-x 1*y 1)+c*(x 0*y 1-x 1*y 0))^2)/2 := by
  rw [cube_family_apply,←(standard 2).sum_sq_inner_right,Fin.sum_univ_two]
  simp only [inner_add_right,real_inner_smul_right,inner_sub_right,standard_inner,
    Fin.zero_ne_one,(show (1:Fin 2)≠0 by decide),ite_true,ite_false]
  ring

theorem standard_apply {n : ℕ} (i j : Fin n) :
    (standard n i) j = if j=i then 1 else 0 := by
  exact (EuclideanSpace.basisFun_inner (Fin n) ℝ (standard n i) j).symm.trans (standard_inner _ _)

theorem cube_family_energy (a b c : ℝ) :
    energy (cubeFamily a b c) = a^2+b^2+c^2 := by
  rw [energy_products _ (standard 2) (standard 2),Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,cube_family_sq,standard_apply,Fin.zero_ne_one,(show (1:Fin 2)≠0 by decide),
    ite_true,ite_false]
  ring

def cubeCurve (t : ℝ) : Tensor 2 2 :=
  cubeFamily (Real.sqrt (1+t)) (Real.sqrt (1-t)/Real.sqrt (1+t^2))
    (t*Real.sqrt (1+t)/Real.sqrt (1+t^2))

theorem cube_curve_zero : cubeCurve 0=diagonal := by
  apply ContinuousLinearMap.coe_inj.mp
  apply TensorProduct.ext'
  intro x y
  change cubeCurve 0 (x ⊗ₜ[ℝ] y) = diagonal (x ⊗ₜ[ℝ] y)
  rw [cubeCurve,cube_family_apply,diagonal_value]
  norm_num
  module

private theorem scaled_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} (hg : ContDiffAt ℝ ⊤ g 0) (X : E) :
    ContDiffAt ℝ ⊤ (fun t => g t • X) 0 := hg.smul contDiffAt_const

theorem cube_curve_analytic : AnalyticAt ℝ cubeCurve 0 := by
  apply ContDiffAt.analyticAt
  unfold cubeCurve cubeFamily
  dsimp only
  have hi : ContDiffAt ℝ ⊤ (fun t : ℝ => t) 0 := contDiffAt_id
  have hc : ContDiffAt ℝ ⊤ (fun _ : ℝ => (1:ℝ)) 0 := contDiffAt_const
  have ha := (hc.add hi).sqrt (by norm_num)
  have hb := (hc.sub hi).sqrt (by norm_num)
  have hr := (hc.add (hi.pow 2)).sqrt (by norm_num)
  refine ((scaled_curve (ha.div_const 2) _).add (scaled_curve ((hb.div hr ?_).div_const 2) _)).add
    (scaled_curve (((hi.mul ha).div hr ?_).div_const 2) _) <;> norm_num

theorem cube_curve_energy {t : ℝ} (ht : |t|≤1) :
    energy (cubeCurve t) = 2+2*t^3/(1+t^2) := by
  have h := abs_le.mp ht
  rw [cubeCurve,cube_family_energy,div_pow,div_pow,mul_pow,Real.sq_sqrt (by linarith : 0≤1+t),
    Real.sq_sqrt (by linarith : 0≤1-t),Real.sq_sqrt (by positivity)]
  field_simp
  ring

end
end StructureCompetition.BinaryMode
