module

public import StructureCompetition.BinaryMode.Frames

/-! Replacing a single row in any orthonormal frame, with its exact trace increment. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def row (T : E →L[ℝ] F) (u : F) := ContinuousLinearMap.adjoint T u

theorem row_inner (T : E →L[ℝ] F) (u : F) (z : E) :
    ⟪row T u,z⟫=⟪u,T z⟫ := ContinuousLinearMap.adjoint_inner_left T z u

theorem inner_row (T : E →L[ℝ] F) (u : F) (z : E) :
    ⟪z,row T u⟫=⟪T z,u⟫ := ContinuousLinearMap.adjoint_inner_right T z u

def replaceRow (T : E →L[ℝ] F) (u : F) (x : E) : E →L[ℝ] F :=
  T + (innerSL ℝ (x-row T u)).smulRight u

theorem replace_self (T : E →L[ℝ] F) (u : F) :
    replaceRow T u (row T u)=T := by
  apply ContinuousLinearMap.ext
  intro z
  change T z + ⟪row T u-row T u,z⟫ • u = _
  rw [sub_self,inner_zero_left,zero_smul,add_zero]

theorem continuous_replace (T : E →L[ℝ] F) (u : F) : Continuous (replaceRow T u) := by
  change Continuous (fun x => T + StrongDual.smulRightL ℝ E F (innerSL ℝ (x-row T u)) u)
  fun_prop

theorem replace_sq (T : E →L[ℝ] F) {u : F} (hu : ‖u‖=1) (x z : E) :
    ‖replaceRow T u x z‖^2 = ‖T z‖^2 - ⟪row T u,z⟫^2 + ⟪x,z⟫^2 := by
  change ‖T z + ⟪x-row T u,z⟫ • u‖^2=_
  rw [norm_add_sq_real,norm_smul,real_inner_smul_right,hu,Real.norm_eq_abs,mul_one,sq_abs,
    inner_sub_left,real_inner_comm u (T z),row_inner]
  ring

theorem replace_energy (T : E →L[ℝ] F) {u : F} (hu : ‖u‖=1) (x : E) :
    energy (replaceRow T u x)=energy T-‖row T u‖^2+‖x‖^2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [energy_basis (replaceRow T u x) b,energy_basis T b]
  simp_rw [replace_sq T hu]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,b.sum_sq_inner_left,b.sum_sq_inner_left]

end
end StructureCompetition.BinaryMode
