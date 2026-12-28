module

public import StructureCompetition.BinaryMode.SkewBlock

/-! First-order energy variation, its basis formula and its exact row-update law. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def moment (A : E →L[ℝ] F) (B : E →L[ℝ] E) : ℝ :=
  LinearMap.trace ℝ E ((LinearMap.adjoint A.toLinearMap).comp (A.comp B).toLinearMap)

theorem moment_basis {ι : Type*} [Fintype ι] (A : E →L[ℝ] F) (B : E →L[ℝ] E)
    (b : OrthonormalBasis ι ℝ E) :
    moment A B = ∑ i, ⟪A (b i),A (B (b i))⟫ := by
  rw [moment,LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.comp_apply,LinearMap.adjoint_inner_right]
  rfl

theorem energy_expand (A : E →L[ℝ] F) (B : E →L[ℝ] E) (t : ℝ) :
    energy (A+t • (A.comp B))=energy A + t*(2*moment A B)+t^2*energy (A.comp B) := by
  let b := stdOrthonormalBasis ℝ E
  rw [energy_basis (A+t • A.comp B) b,energy_basis A b,energy_basis (A.comp B) b,
    moment_basis A B b,Finset.mul_sum, Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ‖A (b i)+t • A (B (b i))‖^2 =
    ‖A (b i)‖^2 + t*(2*⟪A (b i),A (B (b i))⟫) + t^2*‖A (B (b i))‖^2
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem replace_inner (A : E →L[ℝ] F) {u : F} (hu : ‖u‖=1) (x z w : E) :
    ⟪replaceRow A u x z,replaceRow A u x w⟫ =
      ⟪A z,A w⟫ - ⟪row A u,z⟫*⟪row A u,w⟫ + ⟪x,z⟫*⟪x,w⟫ := by
  change ⟪A z+⟪x-row A u,z⟫ • u,A w+⟪x-row A u,w⟫ • u⟫=_
  rw [inner_add_left,inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hu,real_inner_comm u (A z),inner_sub_left,inner_sub_left,row_inner,row_inner]
  ring

omit [FiniteDimensional ℝ E] in
theorem moment_rank_one {ι : Type*} [Fintype ι] (B : E →L[ℝ] E)
    (b : OrthonormalBasis ι ℝ E) (x : E) :
    ∑ i, ⟪x,b i⟫*⟪x,B (b i)⟫ = ⟪x,B x⟫ := by
  have h : ∑ i, ⟪x,b i⟫ • b i=x := by
    simp_rw [real_inner_comm _ x]
    simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr x
  conv_rhs => rhs; rw [←h,map_sum]
  rw [inner_sum]
  simp_rw [map_smul,real_inner_smul_right]

theorem moment_replace (A : E →L[ℝ] F) {u : F} (hu : ‖u‖=1) (x : E) (B : E →L[ℝ] E) :
    moment (replaceRow A u x) B =
      moment A B-⟪row A u,B (row A u)⟫ + ⟪x,B x⟫ := by
  let b := stdOrthonormalBasis ℝ E
  rw [moment_basis _ B b,moment_basis A B b]
  simp_rw [replace_inner A hu]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,moment_rank_one B b,moment_rank_one B b]

end
end StructureCompetition.BinaryMode
