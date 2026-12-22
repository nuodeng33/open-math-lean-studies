module

public import StructureCompetition.BinaryMode.ScaleFrame

/-! Compression after killing sufficiently many directions, with the overlap preserved or increased. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

variable {ι : Type*} [Fintype ι] {v : ι → E}

def joint (A : E →L[ℝ] F) (B : E →L[ℝ] G) : E →L[ℝ] Pair F G :=
  (((WithLp.linearEquiv 2 ℝ (F × G)).symm.toLinearMap).comp
    (A.toLinearMap.prod B.toLinearMap)).toContinuousLinearMap

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
theorem joint_sq (A : E →L[ℝ] F) (B : E →L[ℝ] G) (x : E) :
    ‖joint A B x‖^2 = ‖A x‖^2 + ‖B x‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 (joint A B x)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
theorem joint_inner (A : E →L[ℝ] F) (B : E →L[ℝ] G) (x y : E) :
    ⟪joint A B x,joint A B y⟫ = ⟪A x,A y⟫ + ⟪B x,B y⟫ := rfl

omit [FiniteDimensional ℝ F] in
theorem kernel_rank (A : E →L[ℝ] F) (hv : Orthonormal ℝ v) (hz : ∀ i, A (v i)=0)
    {d : ℕ} (hd : finrank ℝ E ≤ Fintype.card ι+d) :
    finrank ℝ (LinearMap.range A.toLinearMap) ≤ d := by
  have h : Submodule.span ℝ (Set.range v) ≤ LinearMap.ker A.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hz i
  have h' := Submodule.finrank_mono h
  rw [finrank_span_eq_card hv.linearIndependent] at h'
  have e := A.toLinearMap.finrank_range_add_finrank_ker
  omega

def jointProjection (F G : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] : Pair F G →L[ℝ] F :=
  ((LinearMap.fst ℝ F G).comp (WithLp.linearEquiv 2 ℝ (F × G)).toLinearMap).toContinuousLinearMap

theorem joint_projection_bound (x : Pair F G) : ‖jointProjection F G x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem compress (T : E →L[ℝ] F) (D : E →L[ℝ] G) (R : E →L[ℝ] E)
    (hv : Orthonormal ℝ v) (hz : ∀ i, R (v i)=0)
    (hd : finrank ℝ E ≤ Fintype.card ι + finrank ℝ F) :
    ∃ U : E →L[ℝ] F, (∀ x, ‖U x‖^2=‖joint T D (R x)‖^2) ∧
      overlap T (T.comp R) ≤ overlap T U := by
  let A := (joint T D).comp R
  have ha (i) : A (v i)=0 := by rw [show A=_ from rfl,ContinuousLinearMap.comp_apply,hz,map_zero]
  obtain ⟨U,hu,h⟩ := projected_alignment T A (jointProjection F G)
    joint_projection_bound (kernel_rank A hv ha hd)
  exact ⟨U,hu,h⟩

end
end StructureCompetition.BinaryMode
