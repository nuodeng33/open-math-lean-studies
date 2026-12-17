module

public import O5ReluRescaledEigen

@[expose] public section

/-! Scale the physical error by the extracted rate. Power-scale
boundedness may come from the physical residual alone or from the true
Hilbert pair with one auxiliary coordinate. -/
open Filter MeasureTheory Set Finset InnerProductSpace
open scoped Topology NNReal
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFaceOperator MAIS.SelectionUniformFace MAIS.O5Exponential
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scaled_relative_error_tail {y err : ℝ → E} {g : ℝ → ℝ} {b nu C T : ℝ} {w : E} {a : ℝ}
    (hC : 0 ≤ C)
    (hy : Tendsto (fun t => Real.exp (-nu*t) • y t) atTop (𝓝 w))
    (hg : Tendsto (fun t => Real.exp (-nu*t)*g t) atTop (𝓝 a))
    (he : ∀ᵐ t : ℝ, T < t → ‖err t‖ ≤ C*Real.exp (-b*t)*(‖y t‖+g t)) :
    ∃ S ≥ T, ∃ D ≥ 0, ∀ᵐ t : ℝ, S < t →
      ‖Real.exp (-nu*t) • err t‖ ≤ D*Real.exp (-b*t) := by
  have hu := hy.norm.eventually_lt_const (show ‖w‖<‖w‖+1 by linarith)
  have hv := hg.eventually_lt_const (show a < |a| + 1 by linarith only [le_abs_self a])
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hu.and hv)
  let S := max T R
  let D := C*(‖w‖+1+(|a|+1))
  refine ⟨S,le_max_left _ _,D,by positivity,?_⟩
  filter_upwards [he] with t ht hTS
  have hTv := (le_max_left T R).trans_lt hTS
  have hRv := (le_max_right T R).trans hTS.le
  obtain ⟨hY,hG⟩ := hR t hRv
  have hsc : 0 ≤ Real.exp (-nu*t) := (Real.exp_pos _).le
  have hY' : Real.exp (-nu*t)*‖y t‖ ≤ ‖w‖+1 := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hsc] using hY.le
  have hD' := add_le_add hY' hG.le
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hsc]
  refine (mul_le_mul_of_nonneg_left (ht hTv) hsc).trans ?_
  calc
    _ = (C*Real.exp (-b*t))*(Real.exp (-nu*t)*‖y t‖+Real.exp (-nu*t)*g t) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hD' (by positivity)).trans_eq (by dsimp [D]; ring)

section Physical

variable {I G : Type} [Group G] [Fintype G] [Fintype I]

theorem physical_mode_common_eigen_of_relative_pair
    (rate T b C mu nu : ℝ) (s : GateStatus I G) (p y : ℝ → Params I G)
    (err : ℝ → ParameterSpace I G) (w : ParameterSpace I G) (a : ℝ)
    (hb : 0 < b) (hC : 0 ≤ C)
    (hLip : ∀ a c, T ≤ a → a ≤ c → ∃ L : ℝ≥0,
      LipschitzOnWith L (parameterUnpack ∘ y) (Icc a c))
    (hFace : ∀ t ≥ T, physicalIndex (p t) = (residualMask s (y t),residualTied s (y t)))
    (hMode : Tendsto (fun t => Real.exp (-nu*t) • (parameterUnpack (y t), Real.exp (mu*t)))
       atTop (𝓝 (w,a)))
    (hFlow : ∀ᵐ t : ℝ, T < t → HasDerivAt (parameterUnpack ∘ y)
      (physicalAmbientGenerator rate (residualMask s (y t),residualTied s (y t))
        (parameterUnpack (y t))+err t) t ∧
          ‖err t‖ ≤ C*Real.exp (-b*t)*(‖parameterUnpack (y t)‖+Real.exp (mu*t))) :
    ∃ S ≥ T,
      (∀ t ≥ S, w ∈ PhysicalClosedFace s (physicalIndex (p t))) ∧
      (∀ᵐ t : ℝ, S < t → physicalAmbientGenerator rate (physicalIndex (p t)) w = nu • w) := by
  have hy : Tendsto (fun t => Real.exp (-nu*t) • parameterUnpack (y t)) atTop (𝓝 w) :=
    (continuous_fst.tendsto (w,a)).comp hMode
  have hg : Tendsto (fun t => Real.exp (-nu*t)*Real.exp (mu*t)) atTop (𝓝 a) :=
    (continuous_snd.tendsto (w,a)).comp hMode
  obtain ⟨D,hD,K,hK,hErr⟩ := scaled_relative_error_tail hC hy hg
    (hFlow.mono fun _ ht hT => (ht hT).2)
  have hFlow' : ∀ᵐ t : ℝ, D < t → HasDerivAt (parameterUnpack ∘ y)
      (physicalAmbientGenerator rate (residualMask s (y t),residualTied s (y t))
        (parameterUnpack (y t))+err t) t ∧
          ‖Real.exp (-nu*t) • err t‖ ≤ K*Real.exp (-b*t) := by
    filter_upwards [hFlow,hErr] with t ht he hDt
    exact ⟨(ht (hD.trans_lt hDt)).1,he hDt⟩
  obtain ⟨S,hS,hClo,hEg⟩ := physical_scaled_common_late_eigen rate nu D b K s y err w
    hb hK (fun a c ha hac => hLip a c (hD.trans ha) hac) hy hFlow'
  refine ⟨S,hD.trans hS,?_ ,?_⟩
  · intro t ht
    rw [hFace t (hD.trans (hS.trans ht))]
    exact hClo t ht
  · filter_upwards [hEg] with t ht hSt
    rw [hFace t (hD.trans (hS.trans hSt.le))]
    exact ht hSt

theorem physical_mode_common_eigen_of_relative
    (rate T b C nu : ℝ) (s : GateStatus I G) (p y : ℝ → Params I G)
    (err : ℝ → ParameterSpace I G) (w : ParameterSpace I G)
    (hb : 0 < b) (hC : 0 ≤ C)
    (hLip : ∀ a c, T ≤ a → a ≤ c → ∃ L : ℝ≥0,
      LipschitzOnWith L (parameterUnpack ∘ y) (Icc a c))
    (hFace : ∀ t ≥ T, physicalIndex (p t) = (residualMask s (y t),residualTied s (y t)))
    (hMode : Tendsto (fun t => Real.exp (-nu*t) • parameterUnpack (y t)) atTop (𝓝 w))
    (hFlow : ∀ᵐ t : ℝ, T < t → HasDerivAt (parameterUnpack ∘ y)
      (physicalAmbientGenerator rate (residualMask s (y t),residualTied s (y t))
        (parameterUnpack (y t))+err t) t ∧
            ‖err t‖ ≤ C*Real.exp (-b*t)*‖parameterUnpack (y t)‖) :
    ∃ S ≥ T,
      (∀ t ≥ S, w ∈ PhysicalClosedFace s (physicalIndex (p t))) ∧
      (∀ᵐ t : ℝ, S < t → physicalAmbientGenerator rate (physicalIndex (p t)) w = nu • w) := by
  have hg : Tendsto (fun t => Real.exp (-nu*t)*(fun _ : ℝ => (0:ℝ)) t) atTop (𝓝 0) := by
    simp only [mul_zero,tendsto_const_nhds]
  obtain ⟨D,hD,K,hK,hErr⟩ := scaled_relative_error_tail hC hMode hg
    (hFlow.mono fun _ ht hT => by simpa only [add_zero] using (ht hT).2)
  have hFlow' : ∀ᵐ t : ℝ, D < t → HasDerivAt (parameterUnpack ∘ y)
      (physicalAmbientGenerator rate (residualMask s (y t),residualTied s (y t))
        (parameterUnpack (y t))+err t) t ∧
          ‖Real.exp (-nu*t) • err t‖ ≤ K*Real.exp (-b*t) := by
    filter_upwards [hFlow,hErr] with t ht he hDt
    exact ⟨(ht (hD.trans_lt hDt)).1,he hDt⟩
  obtain ⟨S,hS,hClo,hEg⟩ := physical_scaled_common_late_eigen rate nu D b K s y err w
    hb hK (fun a c ha hac => hLip a c (hD.trans ha) hac) hMode hFlow'
  refine ⟨S,hD.trans hS,?_ ,?_⟩
  · intro t ht
    rw [hFace t (hD.trans (hS.trans ht))]
    exact hClo t ht
  · filter_upwards [hEg] with t ht hSt
    rw [hFace t (hD.trans (hS.trans hSt.le))]
    exact ht hSt

end Physical

#print axioms physical_mode_common_eigen_of_relative_pair
#print axioms physical_mode_common_eigen_of_relative
end
end MAIS.O5ExponentialAngular
