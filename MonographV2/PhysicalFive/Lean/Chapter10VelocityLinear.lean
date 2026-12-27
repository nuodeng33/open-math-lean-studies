module

public import Chapter10ShapeNumerator

/-! Passing from the 39 actual coordinates to the two polynomial matrices.
The derivative of either clearing factor is multiplied by a zero residual. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open Marks45 Transition45
noncomputable section

open Filter Topology

def orderedVec (x : Normal) : Vec := pack (ordered (chart x))

private theorem orderedVec_diff {x : Normal} (hp : 0 < x.2.1) :
    DifferentiableAt ℝ orderedVec x := by
  have hz : 0 < discriminant (chart x) := box_positive (positive_arrange hp)
  exact coordinateEquiv.symm.differentiableAt.comp x
    (((ordered_smooth hz).differentiableAt (by simp)).comp x
      (chart_smooth.differentiable (by simp) _))

private theorem residual_chain {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Vec → V} {G : Normal → V} {c : Normal → ℝ} {x : Normal} {a : Normal →L[ℝ] V}
    (hp : 0 < x.2.1) (hf : DifferentiableAt ℝ F (orderedVec x))
    (hg : HasFDerivAt G a x) (hc : DifferentiableAt ℝ c x) (hz : G x = 0)
    (he : F ∘ orderedVec =ᶠ[𝓝 x] fun y => c y • G y) (v : Normal) :
    fderiv ℝ F (orderedVec x) (fderiv ℝ orderedVec x v) = c x • a v := by
  have g := (hc.hasFDerivAt.smul hg).congr_of_eventuallyEq he
  have hh := (hf.hasFDerivAt.comp x (orderedVec_diff hp).hasFDerivAt).unique g
  simp only [hz,ContinuousLinearMap.smulRight_zero,add_zero] at hh
  exact DFunLike.congr_fun hh v

theorem velocity_equations (x v : Normal) (d : Cubic)
    (hp : 0 < x.2.1) (hz : x.1 = centralShape)
    (hx : slice x = nil fiveTarget) (hv : fderiv ℝ slice x v = nil d) :
    ∃ u : Vec, Matrix.mulVec (jac fiveTarget (ordered (chart x))) u =
        gapOrd (ordered (chart x)) ^ 2 • nil d ∧
      Matrix.mulVec (shapeJac (ordered (chart x))) u =
        gapOrd (ordered (chart x)) • v.1 := by
  let c : Normal → ℝ := fun y => gapOrd (ordered (chart y))
  have hc : DifferentiableAt ℝ c x := by
    have hz' : 0 < discriminant (chart x) := box_positive (positive_arrange hp)
    have hg : DifferentiableAt ℝ gapOrd (ordered (chart x)) := by unfold gapOrd; fun_prop
    exact hg.comp x (((ordered_smooth hz').differentiableAt (by simp)).comp x
      ((chart_smooth.differentiable (by simp)).differentiableAt))
  have hu : unpack (orderedVec x) = ordered (chart x) := unpack_pack _
  have ha : ascending (unpack (orderedVec x)) := by
    rw [hu]
    exact ordered_ascending (box_positive (positive_arrange hp))
  have cp : Continuous (fun y : Normal => y.2.1) := continuous_fst.comp continuous_snd
  have ho : ∀ᶠ y in 𝓝 x, 0 < y.2.1 :=
    (cp.continuousAt (x := x)).eventually (lt_mem_nhds hp)
  let u := fderiv ℝ orderedVec x v
  refine ⟨u,?_,?_⟩
  · have hm := packed_matrix (w := fiveTarget) ha
    rw [hu] at hm
    rw [← hm, LinearMap.toMatrix'_mulVec]
    have hG : HasFDerivAt slice (fderiv ℝ slice x) x :=
      ((slice_smooth.differentiable (by simp)).differentiableAt).hasFDerivAt
    have hF : DifferentiableAt ℝ (clearedRows fiveTarget ∘ unpack) (orderedVec x) :=
      (cleared_differentiable ha).comp _ coordinateEquiv.differentiableAt
    have he : (clearedRows fiveTarget ∘ unpack) ∘ orderedVec =ᶠ[𝓝 x]
        fun y => c y ^ 2 • (slice y - nil fiveTarget) := by
      filter_upwards [ho] with y hy
      have hi : 0 < discriminant (chart y) := box_positive (positive_arrange hy)
      change clearedRows fiveTarget (unpack (pack (ordered (chart y)))) = _
      rw [unpack_pack, clearedRows_eq fiveTarget _ (ordered_ascending hi), forget_ordered hi]
      rfl
    have h := residual_chain hp hF (hG.sub_const (nil fiveTarget)) (hc.pow 2)
      (sub_eq_zero.mpr hx) he v
    rw [hv] at h
    exact h
  · have hm := shape_matrix ha
    rw [hu] at hm
    rw [← hm, LinearMap.toMatrix'_mulVec]
    have hG := (ContinuousLinearMap.fst ℝ Shape (ℝ × Rest)).hasFDerivAt (x := x)
    have hF : DifferentiableAt ℝ (shapeNum ∘ unpack) (orderedVec x) :=
      (shape_smooth_at ha).comp _ coordinateEquiv.differentiableAt
    have he : (shapeNum ∘ unpack) ∘ orderedVec =ᶠ[𝓝 x]
        fun y => c y • (y.1 - centralShape) := by
      filter_upwards [ho] with y hy
      have hi : 0 < discriminant (chart y) := box_positive (positive_arrange hy)
      change shapeNum (unpack (pack (ordered (chart y)))) = _
      rw [unpack_pack]
      funext i
      rw [shapeNum_eq (ordered_ascending hi), forget_ordered hi, chart_pure]
      rfl
    exact residual_chain hp hF (hG.sub_const centralShape) hc (sub_eq_zero.mpr hz) he v

#print axioms velocity_equations
end
end StructureCompetition.Physical45.Radial.FiveReduction
