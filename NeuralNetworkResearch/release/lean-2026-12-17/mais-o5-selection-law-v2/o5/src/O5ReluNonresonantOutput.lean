import Batteries.Tactic.OpenPrivate
import O5ReluPhysicalExponentialEndpoint
import O5TerminalTransfer

/-! The original nonresonant exponential-collapse terminal alternative for
centered logits, not just its first parameter mode. Compact Lipschitz and
the exponential-size bound follow from the original integral Clarke path. -/
open Filter MeasureTheory Set Finset InnerProductSpace
open scoped Topology Interval NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionEnergy
open MAIS.SelectionNormalizedFlow MAIS.SelectionExponentialEnvelope MAIS.SelectionNonzeroLimit
open MAIS.O5Exponential MAIS.SelectionFaceTaylor
open private MAIS.O5ExponentialAngular.parameterUnpack_norm from O5ReluPhysicalPackedFlow
open private MAIS.SelectionUniformFace.centeredLogits_zero from MAISSelectionUniformFace
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

theorem physical_output_on_nonresonant_zero_collapse (rate T L : ℝ)
    (p v : ℝ → Params I G) (hL : 0 < L)
    (hpos : ∀ t ≥ T, 0 < normSq (p t)) (hp : ContinuousOn p (Ici T))
    (hp0 : Tendsto p atTop (𝓝 0))
    (hgap : Tendsto (fun t => energyGap rate (p t)) atTop (𝓝 L))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a) :
    (∀ᶠ t in atTop, centeredLogits (p t) = 0) ∨
    ∃ d : ℝ, ∃ W : Tensor G, W ≠ 0 ∧
      Tendsto (fun t => Real.exp (-d*t) • centeredLogits (p t)) atTop (𝓝 W) := by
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
  exact physical_centered_output_exponential_terminal rate T L C p v hL hC₀ hp0 hvel hcl he hpc hl

theorem terminalLogits_on_nonresonant_zero_collapse (rate T L : ℝ)
    (p v : ℝ → Params I G) (hL : 0 < L)
    (hpos : ∀ t ≥ T, 0 < normSq (p t)) (hp : ContinuousOn p (Ici T))
    (hp0 : Tendsto p atTop (𝓝 0))
    (hgap : Tendsto (fun t => energyGap rate (p t)) atTop (𝓝 L))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a) :
    MAIS.O5Regular.HasTerminalLogits p := by
  rcases physical_output_on_nonresonant_zero_collapse rate T L p v hL hpos hp hp0 hgap hvel hcl hFTC with
    hz | ⟨nu,W,hW,hlim⟩
  · exact Or.inl hz
  · exact Or.inr ⟨fun t => Real.exp (-nu*t),W,.of_forall (fun _ => Real.exp_pos _),hW,hlim⟩

#print axioms physical_output_on_nonresonant_zero_collapse
#print axioms terminalLogits_on_nonresonant_zero_collapse
end
end MAIS.O5ExponentialAngular
