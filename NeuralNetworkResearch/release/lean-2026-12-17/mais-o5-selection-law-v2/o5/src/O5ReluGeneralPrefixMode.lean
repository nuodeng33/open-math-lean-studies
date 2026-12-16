import Batteries.Tactic.OpenPrivate
import O5ExponentialAugmentedMode
import MAISSelectionFiniteDescent
import O5ReluPhysicalModeEigen

/-! Each original physical prefix can either terminate in centered-logit
space or extract another nonzero physical mode. The nonzero-prefix case
uses the scalar auxiliary coordinate, which is not part of the physical
parameter trajectory. -/
open Filter MeasureTheory Set Finset InnerProductSpace
open scoped Topology NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionFaceOperator
open MAIS.SelectionUniformFace MAIS.SelectionFaceTaylor MAIS.SelectionNonzeroLimit MAIS.SelectionEnergy
open MAIS.O5Exponential MAIS.SelectionFiniteDescent
open private MAIS.O5ExponentialAngular.parameterUnpack_apply from O5ReluPhysicalPackedFlow
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I] {X : Type*}

private theorem parameterTables_unpack_apply (p : Params I G) :
    parameterTables (parameterUnpack p) = p := by
  rw [MAIS.O5ExponentialAngular.parameterUnpack_apply, parameterTables_pack]

private theorem eventual_physical_output_lipschitz
    (S : Finset X) (r : X → ℝ) (c : X → Params I G) (y : ℝ → Params I G) (last : ℝ)
    (hr : ∀ i ∈ S, last ≤ r i) (hn : ∀ i ∈ S, r i < 0)
    (hy : Tendsto (fun t => Real.exp (-last*t) • y t) atTop (𝓝 0))
    (hy0 : Tendsto y atTop (𝓝 0)) :
    let P := modeSum S r c
    ∃ C : ℝ, ∀ᶠ t in atTop,
      ‖centeredLogits (P t+y t)-centeredLogits (P t)‖ ≤ C*‖parameterUnpack (y t)‖ := by
  dsimp only
  let P := modeSum S r c
  let K := (centeredLip I G : ℝ)
  let B := ‖(parameterTables : ParameterSpace I G →L[ℝ] Params I G)‖
  refine ⟨2*K*B,?_⟩
  have hP : Tendsto P atTop (𝓝 0) := tendsto_modeSum_zero S r c hn
  have hQ : Tendsto (fun t => P t+y t) atTop (𝓝 0) := by simpa only [zero_add] using hP.add hy0
  filter_upwards [physical_output_remainder S r c y last hr hy,
    hP.norm.eventually_lt_const (by simp : ‖(0:Params I G)‖ < 1),
    hQ.norm.eventually_lt_const (by simp : ‖(0:Params I G)‖ < 1)]
    with t hB h₁ h₂
  have hp : ‖y t‖ ≤ B*‖parameterUnpack (y t)‖ := by
    have h := (parameterTables : ParameterSpace I G →L[ℝ] Params I G).le_opNorm (parameterUnpack (y t))
    rw [parameterTables_unpack_apply] at h
    exact h
  have hh : ‖P t+y t‖+‖P t‖ ≤ 2 := by
    change ‖P t‖ < 1 at h₁
    change ‖P t+y t‖ < 1 at h₂
    linarith only [h₁,h₂]
  change _ ≤ _
  refine hB.trans ?_
  calc
    _ ≤ K*2*‖y t‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (NNReal.coe_nonneg _)) (norm_nonneg _)
    _ ≤ K*2*(B*‖parameterUnpack (y t)‖) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem physical_prefix_terminal_or_next_eigenmode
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
    (hcont : ContinuousOn (parameterUnpack ∘ y) (Ici T))
    (hLip : ∀ a z, T ≤ a → a ≤ z → ∃ L : ℝ≥0,
      LipschitzOnWith L (parameterUnpack ∘ y) (Icc a z))
    (hprefix : ∀ᵐ t : ℝ, T < t → ∀ i ∈ S,
      physicalAmbientGenerator rate (physicalIndex (p t)) (parameterUnpack (c i)) =
        r i • parameterUnpack (c i)) :
    (∀ᶠ t in atTop, centeredLogits (p t) = 0) ∨
    (∃ mu : ℝ, ∃ L : Tensor G, L ≠ 0 ∧
      Tendsto (fun t => Real.exp (-mu*t) • centeredLogits (p t)) atTop (𝓝 L)) ∨
    (∃ ν : ℝ, ∃ w : ParameterSpace I G, w ≠ 0 ∧
      Tendsto (fun t => Real.exp (-ν*t) • parameterUnpack (y t)) atTop (𝓝 w) ∧
      ∃ V ≥ T, ∀ᵐ t : ℝ, V < t → physicalAmbientGenerator rate (physicalIndex (p t)) w = ν • w) := by
  classical
  let P := modeSum S r c
  let u := parameterUnpack ∘ y
  obtain ⟨s,U,hU,K,hK,e,hF,hEq⟩ :=
    ae_physical_residual_equation rate T last p v y S r c hrel hr hy hvel hcl hp hprefix
  let f (t : ℝ) := (residualMask s (y t),residualTied s (y t))
  let A := physicalAmbientGenerator (I := I) (G := G) rate
  have hd : ∀ᶠ t in atTop, ‖parameterUnpack (P t+y t)‖ ≤ C₁*Real.exp (-b*t) :=
    hdecay.mono (fun t ht => by rw [← hrel t]; exact ht)
  have he : ∀ᵐ t : ℝ, U+1 ≤ t → ‖e t‖ ≤
      K*‖parameterUnpack (P t+y t)‖*‖centeredLogits (P t+y t)‖ :=
    hEq.mono (fun t ht hT => by rw [← hrel t]; exact (ht (by linarith only [hT])).2)
  obtain ⟨C,hC,hCase⟩ := physical_relative_error_with_optional_scalar S r c y e last b K C₁
    (U+1) hr hn hy hy0 hK hC₁ hd he
  rcases hCase with ⟨hcancel,B,hBound⟩ | ⟨mu,hmu,L,hL,hP,At,hBd⟩
  · rcases physical_exponential_mode_when_prefix_cancels rate T last b C₁ p v y S r c
      hrel hr hn hb hC₁ hy hy0 hvel hcl hp hdecay hcancel hcont hLip hprefix with hz | hmode
    · exact Or.inl hz
    · obtain ⟨ν,w,hw,hν⟩ := hmode
      let T₁ := max U B
      have hTU : T ≤ T₁ := hU.trans (le_max_left _ _)
      have hFlow : ∀ᵐ t : ℝ, T₁ < t → HasDerivAt u (A (f t) (u t)+e t) t ∧
          ‖e t‖ ≤ C*Real.exp (-b*t)*‖u t‖ := by
        filter_upwards [hEq,hBound] with t ht hv ha
        exact ⟨(ht ((le_max_left U B).trans_lt ha)).1,hv ((le_max_right U B).trans ha.le)⟩
      obtain ⟨V,hV,_,hEigen⟩ := physical_mode_common_eigen_of_relative rate T₁ b C ν s p y e w
        hb hC (fun a c ha hac => hLip a c (hTU.trans ha) hac)
        (fun t ht => hF t ((le_max_left _ _).trans ht)) hν hFlow
      exact Or.inr (Or.inr ⟨ν,w,hw,hν,V,hTU.trans hV,hEigen⟩)
  let Q := fun t => hybridPotential rate s (u t)
  let T₁ := max U At
  have hTU : T ≤ T₁ := hU.trans (le_max_left _ _)
  have hcY : ContinuousOn u (Ici T₁) := hcont.mono (fun _ h => hTU.trans h)
  have hQ : ContinuousOn Q (Ici T₁) := (hybridPotential_continuous rate s).comp_continuousOn hcY
  have hFlow : ∀ᵐ t : ℝ, T₁ < t → HasDerivAt u (A (f t) (u t)+e t) t ∧
      ‖e t‖ ≤ C*Real.exp (-b*t)*(‖u t‖+Real.exp (mu*t)) := by
    filter_upwards [hEq,hBd] with t ht hv ha
    exact ⟨(ht ((le_max_left U At).trans_lt ha)).1,hv ((le_max_right U At).trans ha.le)⟩
  obtain ⟨ν,⟨w,a⟩,hw,hν⟩ := augmented_finite_face_mode A
    (physicalAmbientGenerator_symmetric rate) f u e Q T₁ b C mu hb hC hmu hcY
    (fun x z hx hxz => hLip x z (hTU.trans hx) hxz) hQ
    (fun t _ => by simpa only [Q,A,f,u,Function.comp_def,MAIS.O5ExponentialAngular.parameterUnpack_apply]
      using hybridPotential_is_halfRay rate s (y t)) hFlow
  right
  by_cases hw₀ : w = 0
  · subst w
    left
    have ha : a ≠ 0 := by
      intro hn
      apply hw
      rw [hn]
      rfl
    let V := centeredLogits ∘ (parameterTables : ParameterSpace I G →L[ℝ] Params I G)
    let θ := parameterUnpack ∘ p
    let Pp := parameterUnpack ∘ P
    have hGap (t : ℝ) : θ t-Pp t = u t := by
      change parameterUnpack (p t)-parameterUnpack (P t) = parameterUnpack (y t)
      rw [hrel t,map_add]
      dsimp [P]
      abel
    have hwp (t : ℝ) : V (Pp t) = centeredLogits (P t) := by
      change centeredLogits (parameterTables (parameterUnpack (P t))) = _
      rw [parameterTables_unpack_apply]
    have hwθ (t : ℝ) : V (θ t) = centeredLogits (p t) := by
      change centeredLogits (parameterTables (parameterUnpack (p t))) = _
      rw [parameterTables_unpack_apply]
    have hA : Tendsto (rescale ν (fun t => (θ t-Pp t,Real.exp (mu*t)))) atTop (𝓝 (0,a)) := by
      exact hν.congr (fun t => by rw [rescale, hGap])
    have hP0 : Tendsto (rescale mu (V ∘ Pp)) atTop (𝓝 L) := by
      exact hP.congr (fun t => by rw [rescale, Function.comp_apply, hwp] <;> rfl)
    obtain ⟨B,hBL⟩ := eventual_physical_output_lipschitz S r c y last hr hn hy hy0
    have hLipV : ∀ᶠ t in atTop, ‖V (θ t)-V (Pp t)‖ ≤ B*‖θ t-Pp t‖ := by
      filter_upwards [hBL] with t hx
      rw [hwθ, hwp, hGap, hrel t]
      exact hx
    obtain ⟨_,_,hterm,_⟩ := auxiliary_scalar_terminal V hA ha hL hP0 hLipV
    refine ⟨mu, L, hL, hterm.congr (fun t => ?_)⟩
    rw [rescale, Function.comp_apply, hwθ]
  · right
    have hY : Tendsto (fun t => Real.exp (-ν*t) • parameterUnpack (y t)) atTop (𝓝 w) :=
      (continuous_fst.tendsto (w,a)).comp hν
    obtain ⟨V,hV,_,hEigen⟩ := physical_mode_common_eigen_of_relative_pair rate T₁ b C mu ν s p y e w a
      hb hC (fun x z hx hxz => hLip x z (hTU.trans hx) hxz)
      (fun t ht => hF t ((le_max_left _ _).trans ht)) hν hFlow
    exact ⟨ν,w,hw₀,hY,V,hTU.trans hV,hEigen⟩

#print axioms physical_prefix_terminal_or_next_eigenmode
end
end MAIS.O5ExponentialAngular
