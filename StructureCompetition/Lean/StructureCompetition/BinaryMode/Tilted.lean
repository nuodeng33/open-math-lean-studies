module

public import StructureCompetition.BinaryMode.RankTwo

/-! The rectangular stability example in real coordinates, parametrized by c²+s²=1. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

def tilted (c s : ℝ) : Tensor 3 2 :=
  let e := standard 2 0
  let f := standard 2 1
  let b := standard 3
  pure e e (b 0) + pure e f (b 1) + pure f e (c • b 1+s • b 2) + pure f f (-(c • b 0))

theorem tilted_apply (c s : ℝ) (x y : Vec 2) :
    tilted c s (x ⊗ₜ[ℝ] y) =
    (x 0*y 0-c*x 1*y 1) • standard 3 0 + (x 0*y 1+c*x 1*y 0) • standard 3 1 +
      (s*x 1*y 0) • standard 3 2 := by
  let z := x ⊗ₜ[ℝ] y
  change pure _ _ _ z + pure _ _ _ z + pure _ _ _ z + pure _ _ _ z = _
  simp only [z,pure_apply,TensorProduct.inner_tmul,standard,EuclideanSpace.basisFun_inner]
  module

theorem tilted_inner (c s : ℝ) (x y : Vec 2) (w : Vec 3) :
    ⟪w,tilted c s (x ⊗ₜ[ℝ] y)⟫ = (x 0*y 0-c*x 1*y 1) * w 0 +
      (x 0*y 1+c*x 1*y 0) * w 1 + (s*x 1*y 0) * w 2 := by
  rw [tilted_apply]
  simp only [inner_add_left,real_inner_smul_left,real_inner_comm _ w,standard,
    EuclideanSpace.basisFun_inner]

theorem three_sq (w : Vec 3) : ‖w‖^2 = w 0^2+w 1^2+w 2^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,add_assoc]

private theorem norm_three (a b c : ℝ) :
    ‖a • standard 3 0+b • standard 3 1+c • standard 3 2‖^2=a^2+b^2+c^2 := by
  rw [three_sq]
  norm_num [standard_apply]

variable {c s : ℝ}

theorem tilted_product (h : c^2+s^2=1) (x y : Vec 2) :
    ‖tilted c s (x ⊗ₜ[ℝ] y)‖^2 = ‖x‖^2*‖y‖^2-s^2*(x 1)^2*(y 1)^2 := by
  rw [tilted_apply,norm_three,binary_sq,binary_sq]
  linarith only [congrArg (fun a : ℝ => a*(x 1)^2*((y 0)^2+(y 1)^2)) h]

theorem tilted_spectral (h : c^2+s^2=1) : spectral (tilted c s)=1 := by
  apply le_antisymm
  · apply (spectral_le_iff (by decide) _ _).mpr
    intro x hx y hy
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [tilted_product h,hx,hy,one_pow,one_mul]
    exact sub_le_self _ (by positivity)
  let e := standard 2 0
  have he : ‖e‖=1 := (standard 2).norm_eq_one _
  have ht : ‖tilted c s (e ⊗ₜ[ℝ] e)‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [tilted_product h,he]
    norm_num [e,standard_apply]
  exact ht.symm.trans_le (test_le _ he he)

theorem tilted_energy (h : c^2+s^2=1) : energy (tilted c s)=4-s^2 := by
  rw [energy_products _ (standard 2) (standard 2),Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,tilted_product h,OrthonormalBasis.norm_eq_one]
  norm_num [standard_apply]
  ring

end
end StructureCompetition.BinaryMode
