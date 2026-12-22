module

public import StructureCompetition.BinaryMode.Alignment

/-! Finite orthogonal rescalings and exact changes of the norm and overlap. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι : Type*} [Fintype ι] {v : ι → E} {c μ : ι → ℝ}

def adjust (v : ι → E) (c : ι → ℝ) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + ∑ i, (c i-1) • (innerSL ℝ (v i)).smulRight (v i)

theorem adjust_apply (v : ι → E) (c : ι → ℝ) (x : E) :
    adjust v c x = x + ∑ i, ((c i-1)*⟪v i,x⟫) • v i := by
  change x + (ContinuousLinearMap.apply ℝ E x)
    (∑ i, (c i-1) • (innerSL ℝ (v i)).smulRight (v i))=_
  rw [map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (c i-1) • ⟪v i,x⟫ • v i = _
  rw [smul_smul]

theorem adjust_at (hv : Orthonormal ℝ v) (c : ι → ℝ) (i : ι) :
    adjust v c (v i) = c i • v i := by
  classical
  rw [adjust_apply]
  simp [orthonormal_iff_ite.mp hv]
  module

theorem adjust_orth (hv : Orthonormal ℝ v) (c : ι → ℝ) (x : E) (i : ι) :
    ⟪v i,adjust v c x⟫=c i*⟪v i,x⟫ := by
  classical
  rw [adjust_apply,inner_add_right,inner_sum]
  simp [real_inner_smul_right,orthonormal_iff_ite.mp hv]
  ring

theorem adjust_fixed (c : ι → ℝ) {x : E} (h : ∀ i, ⟪v i,x⟫=0) :
    adjust v c x=x := by simp [adjust_apply,h]

theorem adjust_image_inner {A : E →L[ℝ] F}
    (h : ∀ i y, ⟪A (v i),A y⟫=μ i*⟪v i,y⟫) (c : ι → ℝ) (x y : E) :
    ⟪A (adjust v c x),A y⟫ = ⟪A x,A y⟫ +
      ∑ i, (c i-1)*⟪v i,x⟫*(μ i*⟪v i,y⟫) := by
  simp only [adjust_apply,map_add,map_sum,map_smul,inner_add_left,sum_inner,
    real_inner_smul_left,h]

theorem adjust_image_sq {A : E →L[ℝ] F} (hv : Orthonormal ℝ v)
    (h : ∀ i y, ⟪A (v i),A y⟫=μ i*⟪v i,y⟫) (c : ι → ℝ) (x : E) :
    ‖A (adjust v c x)‖^2 = ‖A x‖^2 + ∑ i, ((c i)^2-1)*μ i*⟪v i,x⟫^2 := by
  rw [←real_inner_self_eq_norm_sq,adjust_image_inner h,real_inner_comm (A (adjust v c x)) (A x),
    adjust_image_inner h,real_inner_self_eq_norm_sq,add_assoc,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [adjust_orth hv]
  ring

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem overlap_adjust (A B : E →L[ℝ] F) (v : ι → E) (c : ι → ℝ) :
    overlap A (B.comp (adjust v c)) =
      overlap A B + ∑ i, (c i-1)*⟪A (v i),B (v i)⟫ := by
  let b := stdOrthonormalBasis ℝ E
  rw [overlap_basis A _ b,overlap_basis A B b]
  simp only [ContinuousLinearMap.comp_apply,adjust_apply,map_add,map_sum,map_smul,
    inner_add_right,inner_sum,real_inner_smul_right]
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h : ∑ j, ⟪v i,b j⟫ • b j = v i := by
    simp_rw [real_inner_comm _ (v i)]
    simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr (v i)
  conv_rhs => rhs;lhs;rw [←h,map_sum]
  simp only [map_smul,sum_inner,real_inner_smul_left,Finset.mul_sum,mul_assoc]

end
end StructureCompetition.BinaryMode
