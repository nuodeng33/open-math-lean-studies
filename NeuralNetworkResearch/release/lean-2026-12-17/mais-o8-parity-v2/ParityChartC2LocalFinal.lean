import ParityChartC2Local

/-! # C.6 uses the original training dynamics, not free branch functions. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

theorem actualSlabData_small_step {ι : Type} [Finite ι] (mask : ι → Choice)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0 = unitAxis) {s₀ s₁ X ρ e Rmax : ℝ}
    (he : 0 < e) (hR : 0 < Rmax)
    (hs : ∀ s ∈ Icc s₀ s₁, 0 < qRay s ∧ qRay s^2 < ρ) :
    ∀ᶠ η in 𝓝 (0:ℝ), 0 < η →
      ∃ R > 0, R ≤ Rmax ∧ ∃ A ≥ 0, ∀ a, ActualSlabData η b (mask a) R s₀ s₁ X ρ e A := by
  classical
  let K := Icc s₀ s₁ ×ˢ closedBall (0:Plane) X
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hAll := Filter.eventually_all.mpr (fun a : ι =>
    orthoPair_original_compact hb (mask a) hK (fun y hy => hs y.1 hy.1) he)
  filter_upwards [hAll] with η hη
  intro hpos
  have hA (a : ι) := hη a hpos
  choose A₀ hA₀ hQ using hA
  obtain ⟨A',hA'⟩ := (Set.finite_range A₀).bddAbove
  let A := max 0 A'
  have hAn : 0 ≤ A := le_max_left _ _
  have hAA (a : ι) : A₀ a ≤ A := (hA' ⟨a,rfl⟩).trans (le_max_right _ _)
  have hQ' := Filter.eventually_all.mpr hQ
  obtain ⟨R,hR',hRm,hQr⟩ := eventual_small_closed_radius hQ' hR
  refine ⟨R,hR',hRm,A,hAn,fun a => actualSlabData_of_uniform ?_⟩
  intro r hr y hy
  obtain ⟨h₁,h₂,hc,hd,hv,hDy⟩ := hQr r hr a y hy
  exact ⟨h₁,h₂,hc,hd.trans (mul_le_mul_of_nonneg_right (hAA a) (sq_nonneg r)),hv,hDy⟩

theorem original_c6_interface {ι : Type} [Finite ι] (mask : ι → Choice)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0 = unitAxis)
    {s₀ s₁ X ρ cap γ e At : ℝ}
    (hX : 0 ≤ X) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (he : 0 < e)
    (hγ : 1 < γ) (hm : cap*X+At+cap*e≤X)
    (hs : ∀ s ∈ Icc s₀ s₁, 0 < qRay s ∧ qRay s^2 < ρ)
    (hRange : ∀ a, ∀ s ∈ Icc s₀ s₁,
      qRay s^2 ≤ cap ∧ γ ≤ dilation s-e ∧ ‖affineTranslation b (mask a) s‖ ≤ At) :
    ∀ᶠ η in 𝓝 (0:ℝ), 0 < η →
      ∀ Rmax > 0, ∃ D : Dynamics ι, ∃ C κ : ℝ, Local D ∧ InverseControl D C κ ∧
        D.R≤Rmax ∧ D.ρ=ρ ∧ D.ρ<D.θ ∧ D.θ<1 ∧ 0 ≤ D.k ∧
        D.box=closedBall (0:Plane) X ∧ D.span=Icc s₀ s₁ ∧
        (∀ a, D.rad a=pairRadMap η b (mask a)) ∧
        (∀ a, D.drift a=pairDriftMap η b (mask a)) ∧
        (∀ a, D.F a=pairPlane η b (mask a)) := by
  filter_upwards [actualSlabData_small_step mask hb he (by norm_num : (0:ℝ)<1) hs]
    with η hη
  intro hpos Rmax hRmax
  obtain ⟨R,hR,_,A,hA,hData⟩ := hη hpos
  exact actual_c6_local mask hR hRmax hX hρ hρ' he.le hA hγ hm
    (fun a s hs' => ⟨(hs s hs').1,hRange a s hs'⟩) hData

#print axioms original_c6_interface


end MAIS.CoinLine.ParityChart
