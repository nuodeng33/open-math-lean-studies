import ParityHistSwept
import ParityHistCover
/-! Assemble the geometric fields once per chart. An entire family of
finite counts, not one assumed density per radius, remains upstream. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096
variable {ι : Type} {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
  {mask : ι → Choice} {D : Dynamics ι}

open scoped Classical
variable [Fintype ι] {C κ X : ℝ} {P : Guard ι}

def LocalCounts (D : Dynamics ι) (G : Cone D) (P : Guard ι) (J : Set ℝ) :=
  ∀ s ∈ J, ∃ a b g u H γ : ℝ, ∃ T : Set ℝ,
    s ∈ Ioo a b ∧ 0 < g ∧ 0 ≤ u ∧ 0 ≤ H ∧ 0 ≤ γ ∧ γ < 1 ∧
    (∀ t ∈ Icc a b, idealArea D P t = 0 ∨ g ≤ idealArea D P t) ∧
    MeasurableSet T ∧ volume T < ∞ ∧
    (∀ t ∈ T, ∀ j z, z ∈ slab D → z.1 = 0 → z.2.1 = t →
      |(base (G.P j z) 0).det|⁻¹ ≤ u) ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, Room D r T ∧ window D r a b 0 ⊆ T ∧
      ∀ r' ∈ Icc 0 r, ∀ n, Budget D (Finset.univ : Finset (Fin n → ι))
        (cell D P r' T) u H γ

theorem windows_of_counts (L : Local D) (hk : 0 ≤ D.k)
    (ctrl : InverseControl D C κ) (G : Cone D)
    (B : BorelData D P) (U : UniqueGuards P)
    {S : ℝ → Set Plane} (hS : ∀ t, MeasurableSet (S t))
    (hcl : GuardsClose D P C κ S)
    {F : ℝ} (hF : 0 ≤ F) (hs : ∀ t, 0 ≤ t → volume (S t) ≤ ENNReal.ofReal (F*t))
    {J : Set ℝ} (hc : LocalCounts D G P J) : Windows D P J := by
  intro s h
  obtain ⟨a,b,g,u,N,γ,T,hm,hg,hu,hn,hγ,hγ',hgap,mt,vt,hcost,hW⟩ := hc s h
  let cost := 2*ratioCost G C κ * volume.real D.box + 2*Cost F N γ
  have ht : Tendsto (fun r : ℝ => ratioCost G C κ * r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      ((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul (ratioCost G C κ))
  refine ⟨a,b,g,max cost 0,hm,hg,le_max_right _ _,hgap,?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),hW]
    with r hr hw
  let W : Patch D P T r := ⟨L,hk,C,κ,ctrl,G,B,U,mt,hw.1,S,hS,hcl,u,F,N,γ,hu,hF,hn,
    hγ,hγ',hcost,fun t h => hs t h.1,hw.2.2 r ⟨hw.1.1.1,le_rfl⟩,
    hw.2.2 0 ⟨le_rfl,hw.1.1.1⟩⟩
  exact ⟨T,W,vt,hw.2.1,(show ratioCost G C κ * r < 1/2 from hr).le,le_max_left cost _⟩

theorem physical_windows (L : Local D) (hk : 0 ≤ D.k)
    (ctrl : InverseControl D C κ) (G : Cone D) (hb : b 0 = unitAxis)
    (hX : 0 ≤ X) (hB : D.box = closedBall (0:Plane) X)
    (hs : IsCompact (slab D)) (hv : Convex ℝ (slab D))
    (hi : ∀ a, History.image D a = orthoPair η b (mask a))
    (hm : ∀ a a', (∀ i : Site, H i = 0 →
      (i ∈ pattern (mask a) ↔ i ∈ pattern (mask a'))) → a = a')
    {J : Set ℝ} (hc : LocalCounts D G (physicalGuards η b mask) J) :
    Windows D (physicalGuards η b mask) J := by
  choose K hK hw using fun j => watch_lip η b mask j hs hv
  obtain ⟨F,hF,hv⟩ := swept_bound η hb mask hX (widthConst D C κ) hK
  exact windows_of_counts L hk ctrl G (physical_borel hs hi) (physical_unique hm)
    (swept_m η b mask X (widthConst D C κ) K) (swept_contains hB hK hw) hF hv hc

#print axioms windows_of_counts
#print axioms physical_windows

end MAIS.CoinLine.ParityChart
