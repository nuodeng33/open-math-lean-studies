import ParityChartC3Forward
import ParityChartC3Terminal
import ParityChartC2Lips

/-! # The original Entry is exactly the infinite true guarded survivor cut
by the source half-open terminal interval, for all sufficiently small r. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

theorem qRay_of_halfopen {s : ℝ} (h : s∈Ioc sLo sHi) :
    0<s ∧ Qlo<qRay s ∧ qRay s≤Qhi := by
  have hk := constants.1
  have hls := qBounds.1
  have hus := qBounds.2.1
  have hs : 0<s := (by unfold sLo; positivity : 0<sLo).trans h.1
  refine ⟨hs,?_,?_⟩
  · have hh : (1+Qlo)/Kval<s^2 :=
      (Real.sqrt_lt' hs).mp h.1
    rw [div_lt_iff₀ hk] at hh
    unfold qRay
    linarith only [hh]
  · have hh : s^2≤(1+Qhi)/Kval :=
      (Real.le_sqrt hs.le (by positivity)).mp h.2
    rw [le_div_iff₀ hk] at hh
    unfold qRay
    linarith only [hh]

theorem physical_forever_tendsto {ι : Type} [Fintype ι] {η r s₀ : ℝ}
    {b : OrthonormalBasis (Fin 3) ℝ E3} {D : Dynamics ι} {P : Guard ι} {mask : ι → Choice}
    (h : PhysicalHistory η b D P mask) (L : Local D) (hr : 0<r)
    (hs₀ : 0<s₀) (hSpan : D.span⊆Ici s₀)
    {v : Base} (hv : v∈forever D P r) :
    Tendsto (fun n => finiteLong η b n (r,v)) atTop (𝓝 (terminalCoord η b (r,v))) := by
  obtain ⟨s,_,_,_,heq,hs,_⟩ := physical_forever_terminal h L hr hs₀ hSpan hv
  exact heq ▸ hs

theorem physical_forever_entry {ι : Type} [Fintype ι] {η δ R r s₀ : ℝ}
    {b : OrthonormalBasis (Fin 3) ℝ E3} {D : Dynamics ι} {P : Guard ι} {mask : ι → Choice}
    (h : PhysicalHistory η b D P mask) (L : Local D) (hr : 0<r) (hrR : r<R)
    (hs₀ : 0<s₀) (hSpan : D.span⊆Ici s₀)
    (hEnergy : ∀ z ∈ D.span ×ˢ D.box, ∀ s : ℝ, |s-z.1|≤D.A*r^2 →
       energy (signedRow η b 1 (r,z))-tRay η s<δ)
    {v : Base} (hv : v∈forever D P r) (hV : terminalCoord η b (r,v)∈Ioc sLo sHi) :
    (r,v)∈entryCoords η δ R b := by
  obtain ⟨s,hs,hTo,hFlip,hEq,hlim,hband⟩ := physical_forever_terminal h L hr hs₀ hSpan hv
  rw [←hEq] at hV
  obtain ⟨_,hl,hu⟩ := qRay_of_halfopen hV
  have hTrace := trace_of_end h.eta_pos hs hTo hl hu hFlip
  have hv' : v∈D.span ×ˢ D.box := by
    have hh := (physical_forever_stage h hr hv 0).2.1
    rw [evenChart_zero h.eta_pos b hr v] at hh
    exact hh.2
  have hband0 := hband 0
  change |(evenChart η b r v 0).2.1-s|≤_ at hband0
  rw [evenChart_zero h.eta_pos b hr v,pow_zero,mul_one,abs_sub_comm] at hband0
  have h₀ := hEnergy v hv' s hband0
  change initial η b (r,v) ∈ Entry η δ R
  refine ⟨hTrace,by rwa [initial_amp],by rwa [initial_amp],?_⟩
  change energy (unpack (initial η b (r,v)))-tRay η (terminalCoord η b (r,v))<δ
  rw [←hEq,initial_signedRow h.eta_pos h.axis_basis,rowEq_symm_apply,
    MeasurableEquiv.apply_symm_apply]
  exact h₀

theorem original_entry_is_guarded_survivor {η d δ R margin X s₀ : ℝ}
    {b : OrthonormalBasis (Fin 3) ℝ E3} {D : Dynamics (OpenMasks b)}
    (h : ActualGuardSlab η b D openChoice) (L : Local D) (hg : Guarded η d δ)
    (hδ : 0<δ) (hR : R≤D.R) (hmargin : longitudinalFactor η*R≤margin)
    (hX : transverseBound≤X) (hBox : D.box=closedBall (0:Plane) X)
    (hLong : Icc (sLo-margin) (sHi+margin)⊆D.span)
    (hSpan : D.span⊆Ici s₀) (hs₀ : 0<s₀) (hc : IsCompact D.span) :
    ∀ᶠ r in 𝓝 (0:ℝ), r∈Ioo 0 R →
      fiber (entryCoords η δ R b) r =
        forever D (physicalGuards η b openChoice) r ∩
          (fun v => terminalCoord η b (r,v)) ⁻¹' Ioc sLo sHi := by
  have hK : IsCompact (D.span ×ˢ D.box) := hc.prod D.compact
  have hs : ∀ y∈D.span ×ˢ D.box, 0<y.1 := fun y hy => hs₀.trans_le (hSpan hy.1)
  filter_upwards [small_radius_energy_excess h.eta_pos b hK hs D.hA hδ]
    with r hEnergy hr
  ext v
  constructor
  · exact fun hv => physical_entry_alive h hg hR hmargin hX hBox hLong hv
  · rintro ⟨hv,hV⟩
    exact physical_forever_entry h.toPhysicalHistory L hr.1 hr.2 hs₀ hSpan hEnergy hv hV

theorem fiber_entry_same_radius {η δ r R R' : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hrR : r<R) (hrR' : r<R') :
    fiber (entryCoords η δ R b) r=fiber (entryCoords η δ R' b) r := by
  ext v
  change initial η b (r,v)∈Entry η δ R ↔ initial η b (r,v)∈Entry η δ R'
  simp only [Entry,Set.mem_setOf_eq,initial_amp]
  exact ⟨fun ⟨h,hr,_,hc⟩ => ⟨h,hr,hrR',hc⟩,fun ⟨h,hr,_,hc⟩ => ⟨h,hr,hrR,hc⟩⟩

theorem original_entry_exact_small_cutoff {η d δ margin X s₀ : ℝ}
    {b : OrthonormalBasis (Fin 3) ℝ E3} {D : Dynamics (OpenMasks b)}
    (h : ActualGuardSlab η b D openChoice) (L : Local D) (hg : Guarded η d δ)
    (hδ : 0<δ) (hm : 0<margin)
    (hX : transverseBound≤X) (hBox : D.box=closedBall (0:Plane) X)
    (hLong : Icc (sLo-margin) (sHi+margin)⊆D.span)
    (hSpan : D.span⊆Ici s₀) (hs₀ : 0<s₀) (hc : IsCompact D.span) :
    ∀ᶠ R : ℝ in 𝓝[>] (0:ℝ), ∀ r ∈ Ioo 0 R,
      fiber (entryCoords η δ R b) r =
        forever D (physicalGuards η b openChoice) r ∩
          (fun v => terminalCoord η b (r,v)) ⁻¹' Ioc sLo sHi := by
  let f := longitudinalFactor η
  have hf : 0≤f := by
    change 0≤12000000000000*η/longScale η
    exact div_nonneg (mul_nonneg (by norm_num) h.eta_pos.le) (long_pos h.eta_pos).le
  have hF : 0<f+1 := by linarith
  let R₀ := min D.R (margin/(f+1))
  have hR₀ : 0<R₀ := lt_min D.hR (div_pos hm hF)
  have hDR : R₀≤D.R := min_le_left _ _
  have hMf : f*R₀≤margin := by
    have hh := (le_div_iff₀ hF).mp (show R₀≤margin/(f+1) from min_le_right _ _)
    nlinarith [hR₀.le]
  have hEq := original_entry_is_guarded_survivor h L hg hδ hDR hMf hX hBox hLong hSpan hs₀ hc
  obtain ⟨R₁,hR₁,hR₁₀,hAll⟩ := eventual_small_closed_radius hEq hR₀
  have hEv : ∀ᶠ R : ℝ in 𝓝[>] (0:ℝ), R<R₁ :=
    (gt_mem_nhds hR₁).filter_mono nhdsWithin_le_nhds
  filter_upwards [hEv] with R hR r hr
  have hrr : r<R₀ := hr.2.trans (hR.trans_le hR₁₀)
  rw [fiber_entry_same_radius hr.2 hrr]
  exact hAll r ⟨hr.1.le,(hr.2.trans hR).le⟩ ⟨hr.1,hrr⟩

#print axioms physical_forever_tendsto
#print axioms original_entry_exact_small_cutoff
#print axioms original_entry_is_guarded_survivor


end MAIS.CoinLine.ParityChart
