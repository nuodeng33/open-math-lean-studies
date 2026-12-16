import ParityHistCover
import ParityJoint
import ParityChartC3Terminal
/-! The finite history conditions on the compact chart suffice for the
same positive and negative asymptotic comparison on the original events.
This does not posit the terminal-coordinate density, a positive lower
bound on its support, or a choice jointly measurable in r and s. -/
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


open MAIS.CoinLine.ParityGaussian
variable [Fintype ι] {P : Guard ι} {δ : ℝ}

theorem terminal_interval_support {s : ℝ} (hs : s ∈ Ioc sLo sHi) :
    Qlo ≤ qRay s ∧ qRay s ≤ Qhi := by
  obtain ⟨hp,hl⟩ := compact_arc_lo (Ioc_subset_Icc_self hs)
  have hk := constants.1
  have hu := qBounds.2.1
  have ep := (Real.le_sqrt hp.le (show 0 ≤ (1+Qhi)/Kval by positivity)).mp hs.2
  rw [le_div_iff₀ hk] at ep
  unfold qRay at *
  exact ⟨hl,by linarith only [ep]⟩

theorem terminal_base (M : BorelData D P) :
    IsFiniteMeasure (baseMeasure (volume.restrict (Ioc sLo sHi)) (idealArea D P)) ∧
    (∀ᵐ s ∂baseMeasure (volume.restrict (Ioc sLo sHi)) (idealArea D P),
      Qlo ≤ qRay s ∧ qRay s ≤ Qhi) := by
  constructor
  · change IsFiniteMeasure (ParityChart.density (volume.restrict (Ioc sLo sHi)) (idealArea D P))
    unfold ParityChart.density
    rw [←restrict_withDensity measurableSet_Ioc,
      ←show History.projected Prod.fst (forever D P 0) =
        volume.withDensity (fun s => ENNReal.ofReal (idealArea D P s)) from idealArea_proj M,
      ←projected_cut _ measurable_fst measurableSet_Ioc]
    constructor
    rw [History.projected, Measure.map_apply measurable_fst MeasurableSet.univ,
      Set.preimage_univ,Measure.restrict_apply_univ]
    refine finite_base (D:=D) (T:=Icc sLo sHi) ?_ isCompact_Icc.measure_lt_top
    rintro ⟨s,y⟩ ⟨hy,hs⟩
    exact ⟨Ioc_subset_Icc_self hs,slice_in_box D P s hy⟩
  · apply (withDensity_absolutelyContinuous (volume.restrict (Ioc sLo sHi)) _).ae_le
    exact (ae_restrict_mem measurableSet_Ioc).mono (fun _ hs => terminal_interval_support hs)

theorem entryArea_windows (h : PhysicalHistory η b D P mask)
    (M : BorelData D P) (hw : Windows D P (Icc sLo sHi))
    (L : Local D) {s₀ : ℝ} (hs₀ : 0 < s₀) (hSpan : D.span ⊆ Ici s₀)
    (heq : ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ r ∈ Ioo 0 R,
      fiber (entryCoords η δ R b) r =
        forever D P r ∩ (fun z => terminalCoord η b (r,z)) ⁻¹' Ioc sLo sHi) :
    EntryArea η δ := by
  let f := fun (r : ℝ) (n : ℕ) (z : Base) => finiteLong η b n (r,z)
  let l := fun (r : ℝ) (z : Base) => terminalCoord η b (r,z)
  have hm (r : ℝ) : Measurable (l r) :=
    (terminalCoord_m η b).comp (measurable_const.prodMk measurable_id)
  have hg : ∀ᶠ r : ℝ in 𝓝[>] 0, agrees D P r (f r) ∧ (∀ n, Measurable (f r n)) ∧
      Measurable (l r) ∧
      ∀ z ∈ forever D P r, Tendsto (fun n => f r n z) atTop (𝓝 (l r z)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr'
    have hr (z : Base) (hz : z ∈ forever D P r) :
        Tendsto (fun n => f r n z) atTop (𝓝 (l r z)) := by
      obtain ⟨s,_,_,_,he,ht,_⟩ := physical_forever_terminal h L hr' hs₀ hSpan hz
      rw [he] at ht
      exact ht
    exact ⟨fun n w z hs hk => physicalHistory_agrees h hr' n w z hs hk,
      fun n => (finiteLong_m η b n).comp (measurable_const.prodMk measurable_id),hm r,hr⟩
  obtain ⟨C,hC,hgC⟩ := History.C3 isCompact_Icc hw hg
  obtain ⟨R₀,hR₀,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hgC
  obtain ⟨R,hR,hr,hcut⟩ := ((show ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R from self_mem_nhdsWithin).and
    ((show ∀ᶠ R : ℝ in 𝓝[>] 0, R < R₀ from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR₀)).and heq)).exists
  obtain ⟨hfin,hq⟩ := terminal_base M
  refine ⟨R,C,b,volume.restrict (Ioc sLo sHi),idealArea D P,hR,hC,idealArea_m M,hfin,hq,?_⟩
  intro r hrr
  have hp : RelOn (History.projected (l r) (forever D P r)) (idealArea D P) (C*r) (Icc sLo sHi) :=
    hsub ⟨hrr.1,hrr.2.trans hr⟩
  obtain ⟨q,_,hq',hae⟩ := hp.restrict measurableSet_Ioc Ioc_subset_Icc_self
  refine ⟨q,?_,hae⟩
  rw [hcut r hrr]
  exact (projected_cut _ (hm r) measurableSet_Ioc).trans hq'

#print axioms terminal_base
#print axioms entryArea_windows

end MAIS.CoinLine.ParityChart
