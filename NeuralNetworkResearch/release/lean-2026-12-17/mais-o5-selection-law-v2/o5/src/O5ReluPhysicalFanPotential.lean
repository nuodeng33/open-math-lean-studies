import Batteries.Tactic.OpenPrivate
import O5ExponentialZeroAlternative
import O5ExponentialAmbientFace
import O5ReluResidualFan
import MAISSelectionUniformFace

/-! The residual's actual hybrid ReLU potential and its finitely many
ambient symmetric face operators. The forced linear gates need not
have the sign they used to have on the full parameter path. -/
open Filter Finset Set InnerProductSpace
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionFaceOperator
open MAIS.SelectionFaceTaylor MAIS.SelectionTaylorRemainder MAIS.SelectionUniformFace
open MAIS.O5Exponential
open private MAIS.SelectionFaceOperator.face_tensor from MAISSelectionFaceOperator
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

def residualTied (s : GateStatus I G) (y : Params I G) : GateMask I G :=
  fun i a b => decide (s i a b = none ∧ gate y i a b = 0)

omit [Group G] [Fintype G] [Fintype I] in
private theorem maskTangent_residual (s : GateStatus I G) (y : Params I G) :
    MaskTangent (residualTied s y) y := by
  intro i a b h
  exact (of_decide_eq_true h).2

/-- The very same finite face index controls the physical velocity and
the residual quadratic potential. In particular, resolved gates do
not contribute false equality constraints on the residual. -/
theorem eventually_physical_faces_equal_residual_faces {X : Type*} (S : Finset X) (r : X → ℝ)
    (c : X → Params I G) (y : ℝ → Params I G) (last : ℝ)
    (hr : ∀ i ∈ S, last ≤ r i)
    (hy : Tendsto (fun t => Real.exp (-last*t) • y t) atTop (𝓝 0)) :
    ∃ s : GateStatus I G, ∀ᶠ t in atTop,
      (maskAt (modeSum S r c t + y t),tiedMask (modeSum S r c t+y t)) =
        (residualMask s (y t),residualTied s (y t)) := by
  obtain ⟨s,_,he⟩ := physical_residual_fan S r c y last hr hy
  refine ⟨s,?_⟩
  filter_upwards [he] with t ht
  refine Prod.ext ht.2.1 ?_
  funext i a b
  change decide (gate (modeSum S r c t+y t) i a b = 0) =
    decide (s i a b = none ∧ gate (y t) i a b = 0)
  by_cases h : gate (modeSum S r c t+y t) i a b = 0
  · simp [h,(ht.2.2 i a b).mp h]
  · have h' := (ht.2.2 i a b).not.mp h
    simp [h,h']

def centeredHybrid (s : GateStatus I G) (y : Params I G) : Tensor G :=
  centerTensor (hybridLogits s y)

def hybridPotential (rate : ℝ) (s : GateStatus I G) (x : ParameterSpace I G) : ℝ :=
  -fderiv ℝ tableLoss 0 (centeredHybrid s (parameterTables x))-rate*‖x‖^2

theorem hybridPotential_continuous (rate : ℝ) (s : GateStatus I G) :
    Continuous (hybridPotential rate s) := by
  have hc : Continuous (centerTensor : Tensor G → Tensor G) :=
    centerTensor.continuous_of_finiteDimensional
  have h := (fderiv ℝ tableLoss 0).continuous.comp
    (hc.comp ((continuous_hybridLogits s).comp parameterTables.continuous))
  exact h.neg.sub (continuous_const.mul (continuous_norm.pow 2))

def physicalFaceGenerator (rate : ℝ) (b m : GateMask I G) :
    maskPlane m →L[ℝ] maskPlane m :=
  (2 : ℝ) • (faceOperator b (maskInclusion m)-rate • ContinuousLinearMap.id ℝ (maskPlane m))

def physicalAmbientGenerator (rate : ℝ) (f : FaceIndex I G) :
    ParameterSpace I G →L[ℝ] ParameterSpace I G :=
  ambientFaceOperator (maskPlane f.2) (physicalFaceGenerator rate f.1 f.2)

private theorem physicalFaceGenerator_inner (rate : ℝ) (b m : GateMask I G)
    (x y : maskPlane m) :
    inner ℝ (physicalFaceGenerator rate b m x) y =
      2*(inner ℝ (faceOperator b (maskInclusion m) x) y-rate*inner ℝ x y) := by
  let A := faceOperator b (maskInclusion m)
  change inner ℝ ((2 : ℝ) • (A x - rate • x)) y =
    2 * (inner ℝ (A x) y - rate * inner ℝ x y)
  calc
    _ = 2 * inner ℝ (A x - rate • x) y :=
      real_inner_smul_left (A x - rate • x) y (2 : ℝ)
    _ = _ := by
      rw [inner_sub_left (A x) (rate • x) y, real_inner_smul_left x y rate]

theorem physicalAmbientGenerator_symmetric (rate : ℝ) (f : FaceIndex I G) :
    (physicalAmbientGenerator rate f).toLinearMap.IsSymmetric := by
  apply ambientFaceOperator_symmetric
  intro x y
  change inner ℝ (physicalFaceGenerator rate f.1 f.2 x) y =
    inner ℝ x (physicalFaceGenerator rate f.1 f.2 y)
  let A := faceOperator f.1 (maskInclusion f.2)
  have h : inner ℝ (A x) y = inner ℝ (A y) x :=
    (faceOperator_symmetric f.1 (maskInclusion f.2) x y).trans (real_inner_comm _ _)
  calc
    _ = 2*(inner ℝ (A x) y-rate*inner ℝ x y) := physicalFaceGenerator_inner _ _ _ _ _
    _ = 2*(inner ℝ (A y) x-rate*inner ℝ y x) := by
      rw [h,show inner ℝ x y = inner ℝ y x from real_inner_comm _ _]
    _ = inner ℝ (physicalFaceGenerator rate f.1 f.2 y) x :=
      (physicalFaceGenerator_inner _ _ _ _ _).symm
    _ = _ := real_inner_comm _ _

/-- This equality concerns the original hybrid quadratic correlation,
including resolved gates evaluated even on the opposite residual sign. -/
theorem hybridPotential_is_halfRay (rate : ℝ) (s : GateStatus I G) (y : Params I G) :
    let x := packParameters y
    let f : FaceIndex I G := (residualMask s y,residualTied s y)
    hybridPotential rate s x = ray (physicalAmbientGenerator rate f) x/2 := by
  dsimp only
  let f : FaceIndex I G := (residualMask s y,residualTied s y)
  let w := maskCoordinates f.2 y (maskTangent_residual s y)
  have hw : (w : ParameterSpace I G) = packParameters y := rfl
  have hj : maskInclusion f.2 w = y := by
    change parameterTables (packParameters y) = y
    exact parameterTables_pack y
  have hf : quadratic (faceBilinear f.1 (maskInclusion f.2)) w = centeredHybrid s y := by
    rw [MAIS.SelectionFaceOperator.face_tensor,hj,centeredHybrid,hybridLogits_freeze]
    rfl
  rw [← hw]
  change hybridPotential rate s (w : ParameterSpace I G) =
    ray (ambientFaceOperator (maskPlane f.2) (physicalFaceGenerator rate f.1 f.2)) w / 2
  rw [ambientFaceOperator_ray_subtype,ray,physicalFaceGenerator_inner,real_inner_self_eq_norm_sq]
  rw [faceOperator,operator_quadratic,hf,hybridPotential,hw,parameterTables_pack]
  change _ = (2 * (_ - rate * ‖packParameters y‖ ^ 2)) / 2
  ring

#print axioms eventually_physical_faces_equal_residual_faces
#print axioms physicalAmbientGenerator_symmetric
#print axioms hybridPotential_is_halfRay
end
end MAIS.O5ExponentialAngular
