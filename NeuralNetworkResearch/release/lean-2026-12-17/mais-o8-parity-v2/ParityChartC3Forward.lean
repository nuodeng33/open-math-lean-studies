import ParityChartC3Forever
import ParityChartC3OpenMasks
import ParityChartC3Cut

/-! # Forward registration of every original Entry into the enlarged guarded survivor. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

structure ActualGuardSlab {ι : Type} (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (D : Dynamics ι) (mask : ι → Choice) : Prop where
  eta_pos : 0<η
  axis_basis : b 0=unitAxis
  image_eq : ∀ a, History.image D a=orthoPair η b (mask a)
  rate : ∀ a z, z∈slab D →
    0<z.2.1 ∧ 0<rate η b (mask a) 1 z ∧
    0<(orthoStep η b (mask a) 1 z).2.1 ∧
    0<rate η b Length827Bridge.full (-1) (orthoStep η b (mask a) 1 z)
  non_tied : ∀ a z, z∈slab D → ∀ i : Site, H i≠0 →
    (0<g (signedRow η b 1 z).2 i ↔ 0<H i) ∧
    (0<g (signedRow η b (-1) (orthoStep η b (mask a) 1 z)).2 i ↔ 0<H i)

theorem ActualGuardSlab.toPhysicalHistory {ι : Type} {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {D : Dynamics ι} {mask : ι → Choice} (h : ActualGuardSlab η b D mask) :
    PhysicalHistory η b D (physicalGuards η b mask) mask := by
  refine ⟨h.eta_pos,h.axis_basis,h.image_eq,?_⟩
  intro a z hz hr hG
  obtain ⟨hs,hq,hso,hqo⟩ := h.rate a z hz
  exact ⟨hs,hq,hso,hqo,
    (physicalGuards_iff_masks h.eta_pos b mask a hr hq.ne'
      (fun i hi => (h.non_tied a z hz i hi).1)
      (fun i hi => (h.non_tied a z hz i hi).2)).mp hG⟩

theorem physical_entry_alive {η d δ R r margin X : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {D : Dynamics (OpenMasks b)} (h : ActualGuardSlab η b D openChoice)
    (hg : Guarded η d δ) (hR : R≤D.R) (hmargin : longitudinalFactor η*R ≤ margin)
    (hX : transverseBound≤X) (hBox : D.box=closedBall (0:Plane) X)
    (hSpan : Icc (sLo-margin) (sHi+margin) ⊆ D.span)
    {v : Base} (hv : (r,v)∈entryCoords η δ R b) :
    v∈forever D (physicalGuards η b openChoice) r ∧ terminalCoord η b (r,v)∈Ioc sLo sHi := by
  classical
  let S := initial η b (r,v)
  let ev := evenChart η b r v
  have hE : S∈Entry η δ R := hv
  have hSeen (n : ℕ) := entry_survives_bounded_chart h.eta_pos hg h.axis_basis hE n
  have hA (n : ℕ) : 0<(ev n).1 := (hSeen n).2.1
  have hEven (n : ℕ) : Z η (2*n) S=rowEq.symm (signedRow η b 1 (ev n)) := by
    rw [←initial_signedRow h.eta_pos h.axis_basis]
    exact (hSeen n).1.symm
  have hRad (n : ℕ) : (ev n).1≤D.R := by
    have hE0 : (ev n).1=a (Z η (2*n) S) := by
      rw [←(hSeen n).1,initial_amp]
      rfl
    rw [hE0]
    have ht := entry_amplitude_pair_geom hg hE n
    have hpow : (1-1/10^9:ℝ)^n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact (le_abs_self _).trans (ht.trans ((mul_le_of_le_one_left hE.2.1.le hpow).trans
      (hE.2.2.1.le.trans hR)))
  have hSlab (n : ℕ) : ev n∈slab D := by
    have hLong := entry_chart_uniform_margin h.eta_pos hg hmargin h.axis_basis hE n
    refine ⟨⟨(hA n).le,hRad n⟩,hSpan hLong,?_⟩
    rw [hBox,Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le ((hSeen n).2.2.1.trans hX) ((hSeen n).2.2.2.trans hX)
  have hStep (n : ℕ) : ∃ m : OpenMasks b, physicalGuards η b openChoice m (ev n) ∧
      ev (n+1)=History.image D m (ev n) := by
    obtain ⟨m,hm⟩ := arbitrary_gate_open_mask h.axis_basis (ev n).2.2
    obtain ⟨hs,hq,hso,hqo⟩ := h.rate m (ev n) (hSlab n)
    have hMask : live L (signedRow η b 1 (ev n)).2=pattern (openChoice m) :=
      (mask_members_eq (fun i hi => (h.non_tied m (ev n) (hSlab n) i hi).1)).mpr
        (fun i hi => (hm i hi).trans (signedRow_tie_test h.eta_pos b (hA n) hi).symm)
    have hOdd : unpack (Z η (2*n+1) S) =
        signedRow η b (-1) (orthoStep η b (openChoice m) 1 (ev n)) := by
      rw [←reset η S (2*n) 1,hEven]
      exact physical_ortho_step h.eta_pos h.axis_basis hs (by norm_num : (1:ℝ)^2=1)
        (openChoice m) hq.ne' hMask
    have hNeg : a (Z η (2*n+1) S)<0 := by
      change (unpack (Z η (2*n+1) S)).1<0
      rw [hOdd]
      exact mul_neg_of_neg_of_pos (by norm_num : (-1:ℝ)<0) (mul_pos (hA n) hq)
    have hFull : live L (signedRow η b (-1) (orthoStep η b (openChoice m) 1 (ev n))).2=
        pattern Length827Bridge.full := by
      rw [←hOdd]
      exact (entry_spec hg hE).2.2.2.2.2 (2*n+1) hNeg
    have hG := (physicalGuards_iff_masks h.eta_pos b openChoice m (hA n) hq.ne'
      (fun i hi => (h.non_tied m (ev n) (hSlab n) i hi).1)
      (fun i hi => (h.non_tied m (ev n) (hSlab n) i hi).2)).mpr ⟨hMask,hFull⟩
    refine ⟨m,hG,?_⟩
    have hPair := physical_pair h.eta_pos h.axis_basis hs (openChoice m) hMask hq.ne' hso hFull hqo.ne'
    have hPos : 0<(orthoPair η b (openChoice m) (ev n)).1 := by
      rw [pair_normal_form]
      exact mul_pos (hA n) (mul_pos hq hqo)
    change unchart η b (unpack (Z η (2*(n+1)) S)) = _
    rw [Nat.mul_succ,←reset η S (2*n) 2,hEven,hPair,signedRow_pos h.eta_pos h.axis_basis,
      unchart_chart h.eta_pos b hPos,h.image_eq m]
  choose m hm hn using hStep
  refine ⟨Set.mem_iInter.mpr ?_,terminal_in_halfopen hv⟩
  intro n
  let w : Fin n → OpenMasks b := fun i => m i.val
  have hrun (i : Fin (n+1)) : History.run D w r v i=ev i.val := by
    induction i using Fin.induction with
    | zero =>
      rw [History.run_zero]
      exact (evenChart_zero h.eta_pos b (entryCoords_band hv).1 v).symm
    | succ i ih =>
      rw [History.run_succ,ih]
      exact (hn i.val).symm
  exact ⟨w,fun i => by rw [hrun]; exact hSlab i.val,fun i _ => by rw [hrun]; exact hm i.val⟩

#print axioms physical_entry_alive


end MAIS.CoinLine.ParityChart
