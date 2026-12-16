import ParityScale

/-! O8-Parity v1, §1: existence half of the theorem, with its original
quantifier order. The sign and size of the difference between the two
limits is a separate proof obligation. No assumption on the training
trajectory, a.e. phase stabilization, curvature, or Gaussian scale enters
the choice of the fixed step threshold. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Finset Mixed Real Filter MeasureTheory
open scoped Topology

theorem finite_action : ∀ᶠ η : ℝ in 𝓝 (0:ℝ), 0 < η → ActionInput η := by
  obtain ⟨C,ρ,δ,M₀,h⟩ := barrier_exists
  have hp : 0 < ρ/4000000 := div_pos h.small (by norm_num)
  filter_upwards [low_event h,gt_mem_nhds ηA_pos,gt_mem_nhds hp] with η h₁ h₂ h₃
  intro he
  exact action_of_low h he h₂.le (by linarith) (h₁ he)

theorem endpoint_window :
    ∀ᶠ η : ℝ in 𝓝 (0:ℝ), 0 < η → ∀ᵐ S : State ∂volume,
      Reverses (fun n => Z η n S) →
      Tendsto (fun n => a (Z η n S)) atTop (𝓝 0) ∧
      ∃ U, Tendsto (fun n => u (Z η n S)) atTop (𝓝 U) ∧
        1/((256:ℝ)*L^2) < limitQ η U - 1 ∧ limitQ η U - 1 < 1 ∧
        Alternates (fun n => Z η n S) := by
  filter_upwards [finite_action,lower_of_action,gt_mem_nhds admissible_positive] with η ha hl he'
  intro he
  obtain ⟨hx,hy⟩ := lt_min_iff.mp he'
  exact narrow_ae he hx.le hy (hl he (ha he))

theorem phase_settlement : ∀ᶠ η : ℝ in 𝓝 (0:ℝ), 0 < η → ∀ δ, settles η δ := by
  filter_upwards [finite_action,lower_of_action,gt_mem_nhds admissible_positive] with η ha hl he'
  intro he
  obtain ⟨hx,hy⟩ := lt_min_iff.mp he'
  have hs := sign_of_lower he hx.le hy (hl he (ha he))
  exact settles_of_endpoint he hx.le (endpoint_of_limit he (limit_of_reversal he hx.le
    (reversal_of_sign he hx.le hs)))

theorem parity_limits :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ → ∀ σ : ℝ, 0 < σ →
      Tendsto (fun k => q η σ (2*k)) atTop (𝓝 (limitMass η σ 0)) ∧
      Tendsto (fun k => q η σ (2*k+1)) atTop (𝓝 (limitMass η σ 1)) := by
  obtain ⟨η₀,h₀,h⟩ := Metric.eventually_nhds_iff.mp phase_settlement
  refine ⟨η₀,h₀,?_⟩
  intro η he hη σ hσ
  have h1 := h (y:=η) (by rwa [Real.dist_eq,sub_zero,abs_of_pos he]) he
  exact parity_both η (h1 0) (h1 1) hσ

end MAIS.CoinLine.Parity
