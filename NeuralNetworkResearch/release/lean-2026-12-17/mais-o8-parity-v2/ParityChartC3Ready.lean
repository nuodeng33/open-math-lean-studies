import ParityChartC3Forward
import ParityChartC3GuardStable

/-! # True guard validity on the complete small radial slab.
Uniformity is first in the step, then in the initial radius, and over all
finitely many original open-sector letters. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

theorem half_step_long_positive {η : ℝ} (hη : 0<η) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) (m : Choice) {K : Set (ℝ × Plane)} (hK : IsCompact K)
    (hs : ∀ y∈K, 0<y.1) (h₁ : ∀ y∈K, rate η b m 1 (0,y) ≠ 0) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ y∈K, 0<(orthoStep η b m 1 (r,y)).2.1 := by
  apply hK.eventually_forall_of_forall_eventually
  intro y hy
  have hc : ContinuousAt (fun z : Box => (orthoStep η b m 1 z).2.1) (0,y) :=
    ((orthoStep_analytic η b m 1 (h₁ y hy)).continuousAt.snd).fst
  have hs' : 0<(orthoStep η b m 1 (0,y)).2.1 := by
    change 0<(orthoStep η b m 1 (0,y.1,y.2)).2.1
    rw [orthoStep_zero hη hb]
    exact hs y hy
  exact tendsto_const_nhds.eventually_lt hc.tendsto hs'

theorem actualGuardSlab_small_radius {ι : Type} [Finite ι] (mask : ι → Choice)
    {η : ℝ} (hη : 0<η) {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0=unitAxis)
    {s₀ s₁ X cap : ℝ} (hs₀ : 0<s₀)
    (hAxis : ∀ a : ι, ∀ y ∈ Icc s₀ s₁ ×ˢ closedBall (0:Plane) X,
      0<rate η b (mask a) 1 (0,y) ∧
      0<rate η b Length827Bridge.full (-1) (orthoStep η b (mask a) 1 (0,y)) ∧
      pairRate η b (mask a) (0,y)<cap) :
    ∃ R₀>0, ∀ D : Dynamics ι, D.R≤R₀ →
      D.box=closedBall (0:Plane) X → D.span=Icc s₀ s₁ →
      (∀ a, History.image D a=orthoPair η b (mask a)) → ActualGuardSlab η b D mask := by
  let K := Icc s₀ s₁ ×ˢ closedBall (0:Plane) X
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hs (y : ℝ × Plane) (hy : y∈K) : 0<y.1 := hs₀.trans_le hy.1.1
  have h (a : ι) : ∀ᶠ r in 𝓝 (0:ℝ), ∀ y∈K,
      (0<rate η b (mask a) 1 (r,y) ∧
       0<(orthoStep η b (mask a) 1 (r,y)).2.1 ∧
       0<rate η b Length827Bridge.full (-1) (orthoStep η b (mask a) 1 (r,y))) ∧
      ∀ i : Site, H i≠0 →
       (0<g (signedRow η b 1 (r,y)).2 i ↔ 0<H i) ∧
       (0<g (signedRow η b (-1) (orthoStep η b (mask a) 1 (r,y))).2 i ↔ 0<H i) := by
    obtain ⟨A,hA,hRates⟩ := pair_radius_drift hK (fun y hy => (hAxis a y hy).1)
      (fun y hy => (hAxis a y hy).2.1) (fun y hy => (hAxis a y hy).2.2)
    have h₁ (y : ℝ × Plane) (hy : y∈K) := (hAxis a y hy).1.ne'
    filter_upwards [hRates,half_step_long_positive hη hb (mask a) hK hs h₁,
      non_tied_sign_compact hη b (mask a) hK hs h₁] with r hr hso hN y hy
    exact ⟨⟨(hr y hy).1,hso y hy,(hr y hy).2.1⟩,hN y hy⟩
  obtain ⟨R₀,hR₀,_,hE⟩ := eventual_small_closed_radius (Filter.eventually_all.mpr h)
    (by norm_num : (0:ℝ)<1)
  refine ⟨R₀,hR₀,fun D hR hBox hSpan hEq => ⟨hη,hb,hEq,?_,?_⟩⟩
  · intro a z hz
    have hry : z.1∈Icc 0 R₀ := ⟨hz.1.1,hz.1.2.trans hR⟩
    have hzy : z.2∈K := by
      exact ⟨hSpan ▸ hz.2.1,hBox ▸ hz.2.2⟩
    obtain ⟨h1,h2,h3⟩ := (hE z.1 hry a z.2 hzy).1
    exact ⟨hs z.2 hzy,h1,h2,h3⟩
  · intro a z hz
    have hry : z.1∈Icc 0 R₀ := ⟨hz.1.1,hz.1.2.trans hR⟩
    have hzy : z.2∈K := by
      exact ⟨hSpan ▸ hz.2.1,hBox ▸ hz.2.2⟩
    exact (hE z.1 hry a z.2 hzy).2

#print axioms actualGuardSlab_small_radius


end MAIS.CoinLine.ParityChart
