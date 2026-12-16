import Batteries.Tactic.OpenPrivate
import O5ReluPhysicalZeroPrefixMode

/-! The first true parameter mode on the original nonresonant zero-collapse
branch. This applies the actual physical extraction with an empty prefix
and discharges its Lipschitz and exponential-size prerequisites directly
from the existing integral Clarke path and radial energy estimate. -/
open Filter MeasureTheory Set Finset InnerProductSpace
open scoped Topology Interval NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionEnergy
open MAIS.SelectionNormalizedFlow MAIS.SelectionExponentialEnvelope MAIS.SelectionNonzeroLimit
open MAIS.O5Exponential
open private MAIS.O5ExponentialAngular.parameterUnpack_norm from O5ReluPhysicalPackedFlow
open private MAIS.SelectionUniformFace.centeredLogits_zero from MAISSelectionUniformFace
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

theorem physical_first_mode_on_nonresonant_zero_collapse (rate T L : ℝ)
    (p v : ℝ → Params I G) (hL : 0 < L)
    (hpos : ∀ t ≥ T, 0 < normSq (p t)) (hp : ContinuousOn p (Ici T))
    (hp0 : Tendsto p atTop (𝓝 0))
    (hgap : Tendsto (fun t => energyGap rate (p t)) atTop (𝓝 L))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a) :
    (∀ᶠ t in atTop, centeredLogits (p t) = 0) ∨
    ∃ d : ℝ, ∃ w : ParameterSpace I G, w ≠ 0 ∧
      Tendsto (fun t => Real.exp (-d*t) • parameterUnpack (p t)) atTop (𝓝 w) := by
  classical
  obtain ⟨a,ha,hs⟩ := normSq_exponential_envelope_of_energyGap_limit rate T p v hL hpos hp hgap hvel hcl hFTC
  let C := ‖parameterUnpack (p a)‖ * Real.exp (L*a)
  have hC₀ : 0 ≤ C := by positivity
  have he : ∀ᶠ t in atTop, ‖parameterUnpack (p t)‖ ≤ C*Real.exp (-L*t) := by
    filter_upwards [eventually_ge_atTop a] with t ht
    have hEx : (Real.exp (-L*(t-a)))^2 = Real.exp (-(2*L)*(t-a)) := by
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    have hRd (s : ℝ) : ‖parameterUnpack (p s)‖^2 = normSq (p s) := by
      rw [MAIS.O5ExponentialAngular.parameterUnpack_norm,Real.sq_sqrt (normSq_nonneg _)]
    have h := (sq_le_sq₀ (norm_nonneg (parameterUnpack (p t))) (by positivity :
        0 ≤ ‖parameterUnpack (p a)‖*Real.exp (-L*(t-a)))).mp (by
      rw [mul_pow,hRd t,hRd a,hEx]
      exact hs t ht)
    refine h.trans_eq ?_
    unfold C
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hpc : ContinuousOn (parameterUnpack ∘ p) (Ici T) :=
    parameterUnpack.continuous.comp_continuousOn hp
  have hl (a z : ℝ) (ha : T ≤ a) (haz : a ≤ z) :
      ∃ C : ℝ≥0, LipschitzOnWith C (parameterUnpack ∘ p) (Icc a z) := by
    obtain ⟨B,hB⟩ := trajectory_lipschitz_of_integral_velocity rate T p v hp hvel hcl ha haz
      (fun x y hx _ hxy => hFTC x y (ha.trans hx.1) hxy)
    exact ⟨_,parameterUnpack.lipschitz.comp_lipschitzOnWith hB⟩
  apply physical_exponential_mode_when_prefix_cancels (X := Unit) rate T 0 L C p v p
    ∅ (fun _ => 0) (fun _ => 0) ?_ ?_ ?_ hL hC₀ ?_ hp0 hvel hcl hp0 he ?_ hpc hl ?_
  · intro t
    simp [modeSum]
  · simp
  · simp
  · simpa only [neg_zero,zero_mul,Real.exp_zero,one_smul] using hp0
  · exact .of_forall (fun t => by simp [modeSum,MAIS.SelectionUniformFace.centeredLogits_zero])
  · exact .of_forall (fun _ _ i h => by simp at h)

#print axioms physical_first_mode_on_nonresonant_zero_collapse
end
end MAIS.O5ExponentialAngular
