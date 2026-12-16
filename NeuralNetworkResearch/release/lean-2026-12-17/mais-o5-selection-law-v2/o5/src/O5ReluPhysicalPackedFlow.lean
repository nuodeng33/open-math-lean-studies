import Batteries.Tactic.OpenPrivate
import O5ReluPhysicalFanPotential
import Mathlib.Analysis.Normed.Operator.Banach

/-! The integral Clarke velocity is the ambient Euclidean face generator
plus its original cancellation-sensitive error. Only coordinates change. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionFaceOperator
open MAIS.SelectionUniformFace MAIS.SelectionNonzeroLimit MAIS.SelectionEnergy
open private MAIS.SelectionUniformFace.centeredLogits_zero from MAISSelectionUniformFace
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

private theorem parameterTables_injective :
    Function.Injective (parameterTables : ParameterSpace I G → Params I G) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have h := parameterTables_metric x x
  rw [show parameterTables x = 0 from hx,euclideanCovector_apply_self,
    real_inner_self_eq_norm_sq] at h
  have h0 : normSq (0 : Params I G) = 0 := by
    simp [normSq,networkSqNorm,parameterSqNorm,sqNorm]
  rw [h0] at h
  apply norm_eq_zero.mp
  by_contra hne
  exact (sq_pos_of_ne_zero hne).ne' h.symm

def parameterEquiv : ParameterSpace I G ≃L[ℝ] Params I G :=
  ContinuousLinearEquiv.ofBijective parameterTables
    (LinearMap.ker_eq_bot.mpr parameterTables_injective)
    (LinearMap.range_eq_top.mpr (fun y => ⟨packParameters y,parameterTables_pack y⟩))

def parameterUnpack : Params I G →L[ℝ] ParameterSpace I G :=
  (parameterEquiv : ParameterSpace I G ≃L[ℝ] Params I G).symm.toContinuousLinearMap

private theorem parameterUnpack_apply (p : Params I G) : parameterUnpack p = packParameters p := by
  apply parameterTables_injective
  change parameterEquiv (parameterEquiv.symm p) = parameterTables (packParameters p)
  rw [ContinuousLinearEquiv.apply_symm_apply,parameterTables_pack]

private theorem parameterUnpack_norm (p : Params I G) : ‖parameterUnpack p‖ = Real.sqrt (normSq p) := by
  have h := parameterTables_metric (parameterUnpack p) (parameterUnpack p)
  have hp : parameterTables (parameterUnpack p) = p := by rw [parameterUnpack_apply,parameterTables_pack]
  rw [hp,euclideanCovector_apply_self,real_inner_self_eq_norm_sq] at h
  rw [h,Real.sqrt_sq (norm_nonneg _)]

theorem actual_velocity_ambient {rate K : ℝ} {p v : Params I G}
    (h : ActualFaceEquation rate K p v) :
    let f : FaceIndex I G := (maskAt p,tiedMask p)
    ∃ e : ParameterSpace I G,
      parameterUnpack v = physicalAmbientGenerator rate f (parameterUnpack p)+e ∧
      ‖e‖ ≤ K*‖parameterUnpack p‖*‖centeredLogits p‖ := by
  dsimp only [ActualFaceEquation] at h
  dsimp only
  let f : FaceIndex I G := (maskAt p,tiedMask p)
  obtain ⟨x,y,e,hpx,hvy,hye,he⟩ := h
  have hx : parameterUnpack p = (x : ParameterSpace I G) :=
    parameterTables_injective (by rw [parameterUnpack_apply,parameterTables_pack]; exact hpx.symm)
  have hy : parameterUnpack v = (y : ParameterSpace I G) :=
    parameterTables_injective (by rw [parameterUnpack_apply,parameterTables_pack]; exact hvy.symm)
  refine ⟨(e : ParameterSpace I G),?_ ,?_⟩
  · change _ = (ambientFaceOperator (maskPlane f.2) (physicalFaceGenerator rate f.1 f.2))
      (parameterUnpack p) + _
    rw [hx,hy,ambientFaceOperator_apply_subtype]
    change (y : ParameterSpace I G) = ((physicalFaceGenerator rate f.1 f.2 x+e : maskPlane f.2) : ParameterSpace I G)
    exact congrArg Subtype.val hye
  · rw [parameterUnpack_norm]
    exact he

/-- The true physical path in Euclidean coordinates, with an explicit
difference error not depending on an unmeasurable choice of a witness. -/
theorem ae_physical_path_packed (rate T : ℝ) (p v : ℝ → Params I G)
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hp : Tendsto p atTop (𝓝 0)) :
    let f (t : ℝ) : FaceIndex I G := (maskAt (p t),tiedMask (p t))
    let u := parameterUnpack ∘ p
    let e := fun t => parameterUnpack (v t)-physicalAmbientGenerator rate (f t) (u t)
    ∃ S ≥ T, ∃ K ≥ 0, ∀ᵐ t : ℝ, S < t →
      HasDerivAt u (physicalAmbientGenerator rate (f t) (u t)+e t) t ∧
      ‖e t‖ ≤ K*‖u t‖*‖centeredLogits (p t)‖ := by
  dsimp only
  obtain ⟨r,K,hr,hK,hbound⟩ := uniform_velocity_bound (I := I) (G := G) rate
  have hlim : Tendsto (fun t => ‖centeredLogits (p t)‖) atTop (𝓝 0) := by
    simpa only [MAIS.SelectionUniformFace.centeredLogits_zero,norm_zero,Function.comp_def] using
      ((continuous_centeredLogits.tendsto _).comp hp).norm
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hlim.eventually_lt_const hr)
  let S := max T U
  have hS : T ≤ S := le_max_left _ _
  refine ⟨S,hS,K,hK,?_⟩
  filter_upwards [hvel,hcl,MAIS.SelectionEnergy.ae_tangent_of_hasDerivAt p v] with t ht hc htan htS
  have hD := ht (hS.trans_lt htS)
  have hh := parameterUnpack.hasFDerivAt.comp_hasDerivAt t hD
  have hF := actual_face_equation_of_uniform hbound (htan hD) (hc (hS.trans_lt htS))
    (hU t ((le_max_right T U).trans htS.le))
  obtain ⟨e,he,hbound⟩ := actual_velocity_ambient hF
  have hDiff : parameterUnpack (v t) -
      physicalAmbientGenerator rate (maskAt (p t),tiedMask (p t)) ((parameterUnpack ∘ p) t) = e := by
    rw [show (parameterUnpack ∘ p) t = parameterUnpack (p t) from rfl,he]
    abel
  rw [hDiff]
  exact ⟨hh.congr_deriv he,hbound⟩

#print axioms actual_velocity_ambient
#print axioms ae_physical_path_packed
end
end MAIS.O5ExponentialAngular
