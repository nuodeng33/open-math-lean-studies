module

public import StructureCompetition.BinaryMode.Tangent

/-! A differentiable square-root deformation, restricted to a single Gram eigenspace. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {d : ℕ}

omit [FiniteDimensional ℝ E] in
theorem same_frame_apply (b : OrthonormalBasis (Fin d) ℝ E) (c : Fin d → ℝ) (i : Fin d) :
    frameMap b b c (b i) = c i • b i := by
  rw [frameMap_apply]
  simp [orthonormal_iff_ite.mp b.orthonormal]

def metricMap (b : OrthonormalBasis (Fin d) ℝ E) (a : Fin d → ℝ) (t : ℝ) :=
  frameMap b b (fun i => Real.sqrt (1+t*a i))

omit [FiniteDimensional ℝ E] in
theorem metric_basis (b : OrthonormalBasis (Fin d) ℝ E) (a : Fin d → ℝ) (t : ℝ) (i : Fin d) :
    metricMap b a t (b i)=Real.sqrt (1+t*a i) • b i := same_frame_apply b _ i

omit [FiniteDimensional ℝ E] in
theorem metric_diff (b : OrthonormalBasis (Fin d) ℝ E) (a : Fin d → ℝ) :
    DifferentiableAt ℝ (metricMap b a) 0 := by
  unfold metricMap frameMap
  fun_prop (disch := norm_num)

omit [FiniteDimensional ℝ E] in
theorem metric_zero (b : OrthonormalBasis (Fin d) ℝ E) (a : Fin d → ℝ) :
    metricMap b a 0=ContinuousLinearMap.id ℝ E := by
  apply ContinuousLinearMap.coe_inj.mp
  apply b.toBasis.ext
  intro i
  change metricMap b a 0 (b i)=b i
  rw [metric_basis]
  simp

omit [FiniteDimensional ℝ E] in
theorem metric_fixed {B L : E →L[ℝ] E} (b : OrthonormalBasis (Fin d) ℝ E)
    (a : Fin d → ℝ) (he : ∀ i, B (b i) = a i • b i) (hz : ∀ z, L (B z)=0) (t : ℝ) :
    L.comp (metricMap b a t)=L := by
  apply ContinuousLinearMap.coe_inj.mp
  apply b.toBasis.ext
  intro i
  change L (metricMap b a t (b i)) = L (b i)
  rw [metric_basis,map_smul]
  by_cases ha : a i=0
  · simp [ha]
  have hi := hz (b i)
  rw [he,map_smul] at hi
  rw [(smul_eq_zero.mp hi).resolve_left ha,smul_zero]

omit [FiniteDimensional ℝ E] in
theorem metric_diagonal {B : E →L[ℝ] E} (b : OrthonormalBasis (Fin d) ℝ E)
    (a : Fin d → ℝ) (he : ∀ i, B (b i) = a i • b i)
    (x : E) : ⟪x,B x⟫=∑ i, ⟪b i,x⟫^2 * a i := by
  have e : ∑ i, ⟪b i,x⟫ • b i=x := by
    simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr x
  conv_lhs => rhs;rw [←e,map_sum]
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,he,real_inner_smul_right,real_inner_smul_right,real_inner_comm (b i) x]
  ring

omit [FiniteDimensional ℝ E] in
theorem metric_norm {B : E →L[ℝ] E} (b : OrthonormalBasis (Fin d) ℝ E)
    (a : Fin d → ℝ) (he : ∀ i, B (b i)=a i • b i)
    {t : ℝ} (hp : ∀ i, 0≤1+t*a i) (x : E) :
    ‖metricMap b a t x‖^2=‖x‖^2+t*⟪x,B x⟫ := by
  rw [metricMap,frameMap_sq b b.orthonormal,metric_diagonal b a he,
    ←b.sum_sq_inner_right x,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.sq_sqrt (hp i)]
  ring

theorem metric_energy {B : E →L[ℝ] E} (b : OrthonormalBasis (Fin d) ℝ E)
    (a : Fin d → ℝ) (he : ∀ i, B (b i)=a i • b i)
    {t : ℝ} (hp : ∀ i, 0≤1+t*a i) (A : E →L[ℝ] F) :
    energy (A.comp (metricMap b a t))=energy A+t*moment A B := by
  rw [energy_basis _ b,energy_basis A b,moment_basis A B b,Finset.mul_sum,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.comp_apply,metric_basis,map_smul,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt (hp i),he,map_smul,
    real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

end
end StructureCompetition.BinaryMode
