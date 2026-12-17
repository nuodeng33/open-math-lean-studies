module

public import O5ReluPhysicalResidualFlow

@[expose] public section

/-! Direct use of the finite-face theorem in the physical case where all
retained centered-output modes cancel. No auxiliary scalar is needed.
The occupied-face eigenvector persistence of the next mode is separate. -/
open Filter MeasureTheory Set Finset InnerProductSpace
open scoped Topology NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionFaceOperator
open MAIS.SelectionUniformFace MAIS.SelectionFaceTaylor MAIS.SelectionNonzeroLimit MAIS.SelectionEnergy
open MAIS.O5Exponential
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I] {X : Type*}

set_option maxHeartbeats 1000000 in
theorem physical_exponential_mode_when_prefix_cancels
    (rate T last b C₁ : ℝ) (p v y : ℝ → Params I G)
    (S : Finset X) (r : X → ℝ) (c : X → Params I G)
    (hrel : ∀ t, p t = modeSum S r c t + y t)
    (hr : ∀ i ∈ S, last ≤ r i) (hn : ∀ i ∈ S, r i < 0)
    (hb : 0 < b) (hC₁ : 0 ≤ C₁)
    (hy : Tendsto (fun t => Real.exp (-last*t) • y t) atTop (𝓝 0))
    (hy0 : Tendsto y atTop (𝓝 0))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hp : Tendsto p atTop (𝓝 0))
    (hdecay : ∀ᶠ t in atTop, ‖parameterUnpack (p t)‖ ≤ C₁*Real.exp (-b*t))
    (hcancel : ∀ᶠ t in atTop, centeredLogits (modeSum S r c t) = 0)
    (hcont : ContinuousOn (parameterUnpack ∘ y) (Ici T))
    (hLip : ∀ a z, T ≤ a → a ≤ z → ∃ L : ℝ≥0,
      LipschitzOnWith L (parameterUnpack ∘ y) (Icc a z))
    (hprefix : ∀ᵐ t : ℝ, T < t → ∀ i ∈ S,
      physicalAmbientGenerator rate (physicalIndex (p t)) (parameterUnpack (c i)) =
        r i • parameterUnpack (c i)) :
    (∀ᶠ t in atTop, centeredLogits (p t) = 0) ∨
    ∃ dStar : ℝ, ∃ w : ParameterSpace I G, w ≠ 0 ∧
      Tendsto (fun t => Real.exp (-dStar*t) • parameterUnpack (y t)) atTop (𝓝 w) := by
  classical
  let u := parameterUnpack ∘ y
  obtain ⟨s,U,hU,K,hK,e,hF,hUeq⟩ :=
    ae_physical_residual_equation rate T last p v y S r c hrel hr hy hvel hcl hp hprefix
  let f (t : ℝ) := (residualMask s (y t),residualTied s (y t))
  let A := physicalAmbientGenerator (I := I) (G := G) rate
  have hd' : ∀ᶠ t in atTop, ‖parameterUnpack (modeSum S r c t+y t)‖ ≤ C₁*Real.exp (-b*t) :=
    hdecay.mono (fun t ht => by rw [← hrel t]; exact ht)
  have he' : ∀ᵐ t : ℝ, U+1 ≤ t → ‖e t‖ ≤
      K*‖parameterUnpack (modeSum S r c t+y t)‖*‖centeredLogits (modeSum S r c t+y t)‖ :=
    hUeq.mono (fun t ht hT => by rw [← hrel t]; exact (ht (by linarith only [hT])).2)
  obtain ⟨C,hC,hCase⟩ := physical_relative_error_with_optional_scalar S r c y e last b K C₁
    (U+1) hr hn hy hy0 hK hC₁ hd' he'
  have hBound : ∃ B, ∀ᵐ t : ℝ, B ≤ t → ‖e t‖ ≤ C*Real.exp (-b*t)*‖u t‖ := by
    rcases hCase with ⟨_,B,hBd⟩ | ⟨μ,hμ,L,hL,hLim,_,_⟩
    · exact ⟨B,hBd⟩
    · have hz : Tendsto (fun t => Real.exp (-μ*t) • centeredLogits (modeSum S r c t))
        atTop (𝓝 (0:Tensor G)) :=
        tendsto_const_nhds.congr' (hcancel.mono (fun t h => by
          change (0:Tensor G) = Real.exp (-μ*t) • centeredLogits (modeSum S r c t)
          rw [h,smul_zero]))
      exact (hL (tendsto_nhds_unique hLim hz)).elim
  obtain ⟨B,hB⟩ := hBound
  let V := max U B
  have hV : T ≤ V := hU.trans (le_max_left _ _)
  have hDynamics : ∀ᵐ t : ℝ, V < t →
      HasDerivAt u (A (f t) (u t)+e t) t ∧
        ‖e t‖ ≤ C*Real.exp (-b*t)*‖u t‖ := by
    filter_upwards [hUeq,hB] with t ht hbt htV
    exact ⟨(ht ((le_max_left U B).trans_lt htV)).1,
      hbt ((le_max_right U B).trans htV.le)⟩
  by_cases hNZ : ∀ t ≥ V, u t ≠ 0
  · right
    let E (t : ℝ) := hybridPotential rate s (unit (u t))
    have hu : ContinuousOn u (Ici V) := hcont.mono fun _ h => hV.trans h
    have huc : ContinuousOn (fun t => unit (u t)) (Ici V) :=
      (hu.norm.inv₀ (fun t ht => norm_ne_zero_iff.mpr (hNZ t ht))).smul hu
    have hEc : ContinuousOn E (Ici V) := (hybridPotential_continuous rate s).comp_continuousOn huc
    exact finite_face_exponential_mode_of_compact_lipschitz A
      (physicalAmbientGenerator_symmetric rate) f u e E V b C hb hC hNZ
      (fun a z ha haz => hLip a z (hV.trans ha) haz) hEc
      (fun t _ => normalized_hybrid_is_physical_halfRay rate s (y t)) hDynamics
  · left
    push_neg at hNZ
    obtain ⟨t,ht,hzero⟩ := hNZ
    have hends := relative_linear_zero_persists A f u e ht hb hC
      (fun z hz => hLip V z hV hz) hDynamics hzero
    filter_upwards [eventually_ge_atTop t,hcancel] with z hzt hc
    have hyz : y z = 0 := by
      have h := hends z hzt
      change parameterUnpack (y z) = 0 at h
      have he : parameterEquiv (parameterUnpack (y z)) = y z :=
        ContinuousLinearEquiv.apply_symm_apply _ _
      rw [h,map_zero] at he
      exact he.symm
    rwa [hrel z,hyz,add_zero]

#print axioms physical_exponential_mode_when_prefix_cancels
end
end MAIS.O5ExponentialAngular
