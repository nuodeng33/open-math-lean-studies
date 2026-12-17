module

public import O5AnalyticSlopeSchema

@[expose] public section

/-! A proved uniform change of coordinates between the exact abstract
slope input and the customary open-neighborhood theorem stated only
on standard Euclidean spaces. This does not posit either theorem. -/
open Filter Set InnerProductSpace
open scoped Topology
open MAIS.O5AnalyticSlope

namespace MAIS.O5SlopeCoordinates
noncomputable section

def EuclideanAnalyticSlope : Prop :=
  ∀ (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
    AnalyticAt ℝ F x →
      ∃ α C : ℝ, ∃ U : Set (EuclideanSpace ℝ (Fin n)),
        0 < α ∧ α < 1 ∧ 0 < C ∧ IsOpen U ∧ x ∈ U ∧
          ∀ y ∈ U, |F y-F x|^α ≤ C*‖gradient F y‖

private theorem gradient_change_isometric_coordinates {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (f : E → ℝ) (x : E) (hd : DifferentiableAt ℝ f x) :
    gradient (fun y : F => f (e.symm y)) (e x) = e (gradient f x) := by
  let j := e.symm.toLinearIsometry.toContinuousLinearMap
  have hF : HasFDerivAt f (fderiv ℝ f x) (j (e x)) := by
    simpa only [show j (e x) = x from e.symm_apply_apply x] using hd.hasFDerivAt
  have hD := hF.comp (e x) j.hasFDerivAt
  have hLinear : (fderiv ℝ f x).comp j = toDual ℝ F (e (gradient f x)) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [(hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt).fderiv]
    change inner ℝ (gradient f x) (e.symm v) = inner ℝ (e (gradient f x)) v
    exact (e.inner_map_eq_flip _ _).symm
  rw [hLinear] at hD
  exact (hasGradientAt_iff_hasFDerivAt.mpr hD).gradient

theorem finite_dimensional_local_slope_of_euclidean (hS : EuclideanAnalyticSlope) :
    SmallFiniteDimensionalAnalyticSlope := by
  intro E nrm inn comp dim f x hA
  let n := Module.finrank ℝ E
  let F := EuclideanSpace ℝ (Fin n)
  let e : E ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ E).repr
  let g : F → ℝ := fun y => f (e.symm y)
  have hA' : AnalyticAt ℝ g (e x) := by
    have hh : AnalyticAt ℝ f (e.symm (e x)) := by simpa only [LinearIsometryEquiv.symm_apply_apply] using hA
    exact hh.comp (e.symm.toLinearIsometry.toContinuousLinearMap.analyticAt (e x))
  obtain ⟨α,C,U,hα,hα',hC,hU,hxU,h⟩ := hS n g (e x) hA'
  have hU' : ∀ᶠ y in 𝓝 x, e y ∈ U :=
    e.continuous.continuousAt.tendsto.eventually (hU.mem_nhds hxU)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (hU'.and hA.eventually_analyticAt)
  refine ⟨r/2,half_pos hr,α,hα.le,hα',C,hC,?_⟩
  intro y hy
  have hh := hball ((hy.trans_lt (half_lt_self hr)) : dist y x < r)
  have hSlope := h (e y) hh.1
  have hg := gradient_change_isometric_coordinates e f y hh.2.differentiableAt
  dsimp only [g] at hSlope
  rwa [e.symm_apply_apply,e.symm_apply_apply,hg,e.norm_map] at hSlope

#print axioms finite_dimensional_local_slope_of_euclidean
end
end MAIS.O5SlopeCoordinates
