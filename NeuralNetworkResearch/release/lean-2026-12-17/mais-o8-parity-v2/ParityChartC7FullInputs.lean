import ParityChartC7Original
import ParityChartC7Margin
import ParityHistLogLip

/-! # Fully instantiated original C.6/C.7 chart and graph cone.
Only the compact positive curvature interval and a finite family of prescribed
masks are input. The mathematical comparison of admissible histories is separate. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

theorem original_c7_cone {ι : Type} [Fintype ι] (mask : ι → Choice)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0 = unitAxis)
    {s₀ s₁ Xmin : ℝ} (hspan : s₀≤s₁) (hq : ∀ s ∈ Icc s₀ s₁, 0<qRay s ∧ qRay s<1) :
    ∃ X ρ : ℝ, Xmin≤X ∧ 0≤ρ ∧ ρ<1 ∧
      ∀ᶠ η in 𝓝 (0:ℝ), 0 < η → ∀ Rmax>0,
        ∃ D : Dynamics ι, ∃ C κ : ℝ, ∃ G : Cone D, Local D ∧ InverseControl D C κ ∧
          D.R≤Rmax ∧ D.ρ=ρ ∧ D.ρ<D.θ ∧ 0≤D.k ∧
          D.box=closedBall (0:Plane) X ∧ D.span=Icc s₀ s₁ ∧
          (∀ a, D.rad a=pairRadMap η b (mask a)) ∧
          (∀ a, D.drift a=pairDriftMap η b (mask a)) ∧
          (∀ a, D.F a=pairPlane η b (mask a)) ∧
          ∀ a, G.P a=fderiv ℝ (orthoPair η b (mask a)) := by
  obtain ⟨X,ρ,cap,γ,e,At,hXmin,hX,hρ,hρ',hγ,he,hm,hs,hG,hRange⟩ :=
    affine_box_setup mask b hspan hq
  refine ⟨X,ρ,hXmin,hρ,hρ',?_⟩
  filter_upwards [original_c7_geometry mask hb hX hρ hρ' he hγ hm hs hG hRange] with η hη
  intro hη' Rmax hRmax
  obtain ⟨D,C,κ,M,H,L,I,G,hR,hρD,hθ,hθ',hk,hBox,hSpan,hr,hd,hF⟩ := hη hη' Rmax hRmax
  have hC : IsCompact (slab D) := by
    rw [slab,hBox,hSpan]
    exact (chartSlab_compact D.R s₀ s₁ X)
  have hV : Convex ℝ (slab D) := by
    rw [slab,hBox,hSpan]
    exact (chartSlab_convex D.R s₀ s₁ X)
  obtain ⟨K,hK,hLip⟩ := cone_lip G.hH hC hV G.smooth G.invertible
  exact ⟨D,C,κ,G.toCone hK hθ.le hθ' hLip,L,I,hR,hρD,hθ,hk,hBox,hSpan,hr,hd,hF,fun _=>rfl⟩

#print axioms original_c7_cone


end MAIS.CoinLine.ParityChart
