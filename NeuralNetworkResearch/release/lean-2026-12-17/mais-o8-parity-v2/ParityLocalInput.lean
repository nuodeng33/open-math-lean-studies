import ParityStrictEleven

/-! §1 conclusion from the two explicit, local outstanding inputs.
    The first is the almost sure selected-ray theorem outside the
    energy tail.  The second compares only one positive physical region
    and a negative *entry* event, not all negative starts. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed MeasureTheory Real Set Filter
open scoped Topology

def LocalXI (η : ℝ) : Prop :=
  ∃ d δ R ε cp cn : ℝ, Guarded η d δ ∧ 0 < δ ∧ 0 < R ∧ 0 < ε ∧ 0 < cn ∧ cn < cp ∧
    ∃ J err : ℝ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, (cp-err β)*J β ≤ mass (plus η) β ∧
        mass (NegEntry η δ R ε) β ≤ (cn+err β)*J β

theorem strict_mass :
    ∀ᶠ η : ℝ in 𝓝 0, 0 < η → RayInput η → LocalXI η →
      ∀ᶠ β : ℝ in atTop, mass (minus η) β < mass (plus η) β := by
  filter_upwards [excise_mass] with η h
  rintro he hr ⟨d,δ,R,ε,cp,cn,hg,hδ,hR,hε,hc,hgap,J,err,herr,hxi⟩
  obtain ⟨b,c,hb,hbc,ht⟩ := h he hr d δ R ε hg hδ hR hε
  refine strict_eleven (J:=J) (T:=tailConstant c) hb hbc hc hgap herr ?_
  filter_upwards [hxi,ht] with β hi hx
  exact ⟨hi.1,hx.trans (add_le_add hi.2 le_rfl)⟩

def PaperStatement : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
    (∀ σ, 0 < σ →
      Tendsto (fun k => q η σ (2*k)) atTop (𝓝 (limitMass η σ 0)) ∧
      Tendsto (fun k => q η σ (2*k+1)) atTop (𝓝 (limitMass η σ 1))) ∧
    (∀ᶠ σ : ℝ in 𝓝[>] 0, limitMass η σ 1 < limitMass η σ 0) ∧
    (∀ σ : ℝ, 0 < σ → ∀ᶠ s in 𝓝[≠] σ, limitMass η s 0 ≠ limitMass η s 1) ∧
    (∀ᶠ σ : ℝ in 𝓝[>] 0, ¬ ∃ l : ℝ, Tendsto (q η σ) atTop (𝓝 l))

theorem paper_of_local_inputs
    (hr : ∀ᶠ η : ℝ in 𝓝 0, 0 < η → RayInput η)
    (hx : ∀ᶠ η : ℝ in 𝓝 0, 0 < η → LocalXI η) : PaperStatement := by
  obtain ⟨η₀,h₀,h⟩ := Metric.eventually_nhds_iff.mp
    (phase_settlement.and (strict_mass.and (hr.and hx)))
  refine ⟨η₀,h₀,?_⟩
  intro η he hη
  obtain ⟨hs,hm,h₁,h₂⟩ := h (y:=η) (by rwa [Real.dist_eq,sub_zero,abs_of_pos he])
  exact scalar_conclusion η (hs he 0) (hs he 1) (hm he (h₁ he) (h₂ he))

end MAIS.CoinLine.Parity.Original
