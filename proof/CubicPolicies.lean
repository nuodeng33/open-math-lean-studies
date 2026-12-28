module
public import MatrixNormPolicies
public import StructureCompetition.CubicMenus.Native
@[expose] public section
namespace StructureCompetition.ChapterEight
open Set Topology MatrixPolynomial CubicMenus OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {t a : ℝ}

/-- The exact extrema of CUBIC-MENUS §1 concern the actual upstairs robust/stable policies.
Here the nonempty-component requirements from the prior presentation bound follow from
semialgebraicity; no extra upstairs nonemptiness or density is imposed. -/
theorem cubic_actual_presentation (ht : 1 ≤ t) (ha : 0 < a)
    {Q : Type*} [TopologicalSpace Q] (q : Q → HermitianMat 𝕜 n)
    (hq : SemiGeometry.Presents (toHermitianSubmodule (𝕜 := 𝕜) (n := n)) q)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K) (hne : K.Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    W_inf_R (cubic ht a ∘ q) K = 0 ∧ W_inf_M (cubic ht a ∘ q) K = 0 ∧
    W (normCut ht (2*a^3)) K j ≤ W_R (cubic ht a ∘ q) K j ∧
    W (normCut ht (2*a^3)) K j ≤ W_M (cubic ht a ∘ q) K j := by
  let f := cubic (𝕜 := 𝕜) (n := n) ht a
  have hF := matPoly_recode_dense (cubicPoly a) (schattenEquiv 𝕜 n ht)
  have hc : Continuous f := (schattenEquiv 𝕜 n ht).continuous.comp (continuous_matPoly _)
  have hR := presentation_robust_dense toHermitianSubmodule.toHomeomorph q hq
  obtain ⟨hR₀,hM₀⟩ := adaptive_component_errors f q hc hq.1 hq.2.1 hR hF K
  obtain ⟨hN₁,hN₂⟩ := upstairs_nonempty f q hc hq.1 hq.2.1 hR hF
  obtain ⟨hz,hn,hm⟩ := cubic_presentation_minimality ht ha hK hne hq.1 hq.2.1 hj
  have hz' := (W_inf_target_comp f hq.2.1 K).symm.trans hz
  exact ⟨hR₀.trans hz',hM₀.trans hz',hn hN₁,hm hN₂⟩
end StructureCompetition.ChapterEight
