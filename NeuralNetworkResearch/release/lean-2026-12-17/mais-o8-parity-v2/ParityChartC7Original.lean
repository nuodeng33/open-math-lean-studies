import ParityChartC7Geometry

/-! # Original finite-word geometry under exactly the nested small-step limits.
This is not the full Jacobian comparison: the log-determinant Lipschitz field
is the separate remaining input to a History.Cone. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

theorem ActualSlabData.shrink {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3} {m : Choice}
    {R R' s₀ s₁ X ρ e A : ℝ} (h : ActualSlabData η b m R s₀ s₁ X ρ e A)
    (hRR : R'≤R) : ActualSlabData η b m R' s₀ s₁ X ρ e A := by
  have hs (z : Box) (hz : z ∈ chartSlab R' s₀ s₁ X) : z ∈ chartSlab R s₀ s₁ X :=
    ⟨⟨hz.1.1,hz.1.2.trans hRR⟩,hz.2⟩
  exact ⟨fun z hz => h.rates z (hs z hz),fun z hz => h.drift z (hs z hz),
    fun z hz => h.value z (hs z hz),fun z hz => h.diff z (hs z hz)⟩

theorem original_c7_geometry {ι : Type} [Finite ι] (mask : ι → Choice)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0 = unitAxis)
    {s₀ s₁ X ρ cap γ e At : ℝ}
    (hX : 0 ≤ X) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (he : 0 < e)
    (hγ : 1 < γ) (hm : cap*X+At+cap*e≤X)
    (hs : ∀ s ∈ Icc s₀ s₁, 0 < qRay s ∧ qRay s^2 < ρ)
    (hG : ∀ s ∈ Icc s₀ s₁, γ ≤ dilation s-e)
    (hRange : ∀ a, ∀ s ∈ Icc s₀ s₁,
      qRay s^2 ≤ cap ∧ ‖affineTranslation b (mask a) s‖ ≤ At) :
    ∀ᶠ η in 𝓝 (0:ℝ), 0 < η →
      ∀ Rmax > 0, ∃ D : Dynamics ι, ∃ C κ M H : ℝ,
        Local D ∧ InverseControl D C κ ∧
        Geometry D (fun a z => fderiv ℝ (orthoPair η b (mask a)) z) M H ∧
        D.R≤Rmax ∧ D.ρ=ρ ∧ D.ρ<D.θ ∧ D.θ<1 ∧ 0≤D.k ∧
        D.box=closedBall (0:Plane) X ∧ D.span=Icc s₀ s₁ ∧
        (∀ a, D.rad a=pairRadMap η b (mask a)) ∧
        (∀ a, D.drift a=pairDriftMap η b (mask a)) ∧
        (∀ a, D.F a=pairPlane η b (mask a)) := by
  filter_upwards [actualSlabData_small_step mask hb he (by norm_num : (0:ℝ)<1) hs]
    with η hη
  intro hpos Rmax hRmax
  obtain ⟨R₀,hR₀,_,A,hA,hD⟩ := hη hpos
  obtain ⟨D,C,κ,L,I,hRD,hEq,hθ,hθ',hk,hB,hS,hr,hd,hF⟩ :=
    actual_c6_local mask hR₀ (lt_min hR₀ hRmax) hX hρ hρ' he.le hA hγ hm
      (fun a s hz => ⟨(hs s hz).1,(hRange a s hz).1,hG s hz,(hRange a s hz).2⟩) hD
  have hDat (a : ι) : ActualSlabData η b (mask a) D.R s₀ s₁ X D.ρ e A := by
    rw [hEq]
    exact (hD a).shrink (hRD.trans (min_le_left _ _))
  obtain ⟨R,hR,hRR,M,H,G⟩ := physical_c7_geometry D mask hθ hθ' hB hS hr hd hF hDat
    (fun s hz => hγ.le.trans (hG s hz))
  exact ⟨History.shrink D R hR,C,κ,M,H,L.shrink hR hRR,I.shrink hR hRR,G,
    hRR.trans (hRD.trans (min_le_right _ _)),hEq,hθ,hθ',hk,hB,hS,hr,hd,hF⟩

def Geometry.toCone {ι : Type} {D : Dynamics ι} {P : ι → Box → Tangent}
    {M H K : ℝ} (G : Geometry D P M H) (hK : 0≤K)
    (hs : D.ρ≤D.θ) (ht : D.θ<1)
    (hlog : ∀ a u v, u ∈ slab D → v ∈ slab D → v.1=0 →
      ∀ t ∈ Icc u.1 D.R, ∀ A, smallSlope M A (H*t) →
        |Real.log (base (P a u) A).det-Real.log (base (P a v) 0).det| ≤ K*(dist u v+H*t)) :
    Cone D :=
  ⟨P,M,H,K,G.hH,hK,hs,ht,G.diff,G.invertible,G.flat,G.advance,hlog⟩

#print axioms original_c7_geometry


end MAIS.CoinLine.ParityChart
