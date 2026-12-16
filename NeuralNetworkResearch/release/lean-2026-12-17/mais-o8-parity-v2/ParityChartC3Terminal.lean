import ParityChartC3Forever
import ParityChartC3Energy

/-! # Every infinite actual survivor alternates and converges to the physical ray.
Finitely many analytic frozen half-step maps share the same true fixed row. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

theorem frozenRow_fixes_terminal {η s : ℝ} (hη : 0<η) (hs : 0<s) (m : Choice) :
    frozenRow η (pattern m) (0,terminal η s) = (0,terminal η s) := by
  have hc : baseSum m (fun i => g (terminal η s) i)=0 :=
    centered m (div_pos hs (Real.sqrt_pos.mpr hη))
  simpa only [one_mul,mul_zero,zero_mul,hc,sub_zero,add_zero,zero_smul] using
    frozenRow_components η 1 0 m (terminal η s)

theorem tendsto_finite_choice {ι X Y : Type*} [Finite ι] [TopologicalSpace X]
    [TopologicalSpace Y] {f : ℕ → X} {x : X} {g : ℕ → Y} {y : Y}
    (hf : Tendsto f atTop (𝓝 x)) (G : ι → X → Y)
    (hG : ∀ a, ContinuousAt (G a) x) (hY : ∀ a, G a x=y)
    (hg : ∀ n, ∃ a, g n=G a (f n)) : Tendsto g atTop (𝓝 y) := by
  refine tendsto_def.mpr ?_
  intro U hU
  have h1 (i : ι) : ∀ᶠ n in atTop, G i (f n)∈U := by
    have he := (hG i).tendsto.comp hf
    rw [hY i] at he
    exact he.eventually hU
  filter_upwards [Filter.eventually_all.mpr h1] with n hn
  obtain ⟨i,hi⟩ := hg n
  change g n∈U
  rw [hi]
  exact hn i

theorem tendsto_even_odd {X : Type*} [TopologicalSpace X] {f : ℕ → X} {x : X}
    (hE : Tendsto (fun n => f (2*n)) atTop (𝓝 x))
    (hO : Tendsto (fun n => f (2*n+1)) atTop (𝓝 x)) : Tendsto f atTop (𝓝 x) := by
  refine tendsto_def.mpr ?_
  intro U hU
  obtain ⟨e,he⟩ := eventually_atTop.mp (hE.eventually hU)
  obtain ⟨o,ho⟩ := eventually_atTop.mp (hO.eventually hU)
  refine eventually_atTop.mpr ⟨2*max e o,fun n hn => ?_⟩
  have hm : max e o≤n/2 := by omega
  have h₀ : e≤n/2 := (le_max_left e o).trans hm
  have h₁ : o≤n/2 := (le_max_right e o).trans hm
  change f n∈U
  by_cases hn' : n%2=0
  · rw [show n=2*(n/2) by omega]
    exact he _ h₀
  · rw [show n=2*(n/2)+1 by omega]
    exact ho _ h₁

theorem physical_forever_terminal {ι : Type} [Fintype ι] {η r s₀ : ℝ}
    {b : OrthonormalBasis (Fin 3) ℝ E3} {D : Dynamics ι} {P : Guard ι} {mask : ι → Choice}
    (h : PhysicalHistory η b D P mask) (L : Local D) (hr : 0<r)
    (hs₀ : 0<s₀) (hSpan : D.span ⊆ Ici s₀)
    {v : Base} (hv : v∈forever D P r) :
    let S := initial η b (r,v)
    ∃ slim>0, ToEnd η (fun n => Z η n S) (terminal η slim) ∧
      EveryFlip (fun n => Z η n S) ∧ slim=terminalCoord η b (r,v) ∧
      Tendsto (fun n => finiteLong η b n (r,v)) atTop (𝓝 slim) ∧
      ∀ n, |finiteLong η b n (r,v)-slim|≤D.A*(r*D.ρ^n)^2 := by
  let S := initial η b (r,v)
  let u := evenChart η b r v
  have hStage (n : ℕ) := physical_forever_stage h hr hv n
  obtain ⟨hR,_,slim,hS,hB⟩ := physical_forever_longitude h L hr hv
  have hslim : 0<slim := hs₀.trans_le (ge_of_tendsto hS (Eventually.of_forall fun n =>
    hSpan (hStage n).2.1.2.1))
  have hsigned (n : ℕ) : unpack (Z η (2*n) S)=signedRow η b 1 (u n) := by
    rw [(hStage n).2.2.1,rowEq_symm_apply,MeasurableEquiv.apply_symm_apply]
  let Q : Plane →L[ℝ] Hidden3 := LinearMap.toContinuousLinearMap
    {toFun:=planeH b,map_add':=planeH_add b,map_smul':=planeH_smul b}
  obtain ⟨C,hC⟩ := (D.compact.image_of_continuousOn (Q.continuous.norm).continuousOn).bddAbove
  have hx (n : ℕ) : ‖planeH b (u n).2.2‖ ≤ C := hC ⟨(u n).2.2,(hStage n).2.1.2.2,rfl⟩
  have hU (n : ℕ) : 0<(u n).1 := (hStage n).1
  have hlimits := chart_physical_limit_of_rows (σ:=fun _=>1) hR hU hS
    (fun _ => by norm_num) hx hsigned
  have hEven : Tendsto (fun n => unpack (Z η (2*n) S)) atTop (𝓝 (0,terminal η slim)) :=
    hlimits.1.prodMk_nhds hlimits.2
  have ho (n : ℕ) :
      ∃ m : ι, unpack (Z η (2*n+1) S) =
        frozenRow η (pattern (mask m)) (unpack (Z η (2*n) S)) ∧ a (Z η (2*n+1) S)<0 := by
    obtain ⟨m,hm,_⟩ := (hStage n).2.2.2
    obtain ⟨hs,hq,_,_,hMask,_⟩ := h.step m (u n) (hStage n).2.1 (hU n) hm
    have hg : live MAIS.CoinLine.Parity.L (MAIS.CoinLine.Parity.u (Z η (2*n) S))=pattern (mask m) := by
      rw [show MAIS.CoinLine.Parity.u (Z η (2*n) S)=(signedRow η b 1 (u n)).2 from congrArg Prod.snd (hsigned n)]
      exact hMask
    have hQ := (frozenRow_step (η:=η) hg).symm
    rw [reset] at hQ
    refine ⟨m,hQ,?_⟩
    change (unpack (Z η (2*n+1) S)).1<0
    rw [hQ,hsigned n,frozen_readout h.eta_pos hs (by norm_num : (1:ℝ)^2=1)]
    simpa only [neg_mul,one_mul] using neg_lt_zero.mpr (mul_pos (hU n) hq)
  have hOdd : Tendsto (fun n => unpack (Z η (2*n+1) S)) atTop (𝓝 (0,terminal η slim)) :=
    tendsto_finite_choice hEven (fun a => frozenRow η (pattern (mask a)))
      (fun a => (frozenRow_hasDeriv η (pattern (mask a)) _).continuousAt)
      (fun a => frozenRow_fixes_terminal h.eta_pos hslim (mask a))
      (fun n => ⟨(ho n).choose,(ho n).choose_spec.1⟩)
  have hRow := tendsto_even_odd (f := fun n => unpack (Z η n S)) hEven hOdd
  have hpos (n : ℕ) : 0<a (Z η (2*n) S) := by
    change 0<(unpack (Z η (2*n) S)).1
    rw [hsigned n]
    simpa only [signedRow,one_mul] using hU n
  have hneg (n : ℕ) : a (Z η (2*n+1) S)<0 := (ho n).choose_spec.2
  have hp (n : ℕ) (he : n%2=0) : 0<a (Z η n S) := by
    rw [show n=2*(n/2) by omega]
    exact hpos _
  have hn (n : ℕ) (he : n%2=1) : a (Z η n S)<0 := by
    rw [show n=2*(n/2)+1 by omega]
    exact hneg _
  have hf : EveryFlip (fun n => Z η n S) := by
    intro n
    by_cases hh : n%2=0
    · exact iff_of_false (hn (n+1) (by omega)).not_gt (not_not.mpr (hp n hh))
    · exact iff_of_true (hp (n+1) (by omega)) (hn n (by omega)).not_gt
  have hA' : Tendsto (fun n => a (Z η n S)) atTop (𝓝 0) :=
    ((show Continuous (fun t : Mixed.Row => t.1) from continuous_fst).tendsto
      (0,terminal η slim)).comp hRow
  have hU' : Tendsto (fun n => MAIS.CoinLine.Parity.u (Z η n S)) atTop (𝓝 (terminal η slim)) :=
    ((show Continuous (fun t : Mixed.Row => t.2) from continuous_snd).tendsto
      (0,terminal η slim)).comp hRow
  have hTo : ToEnd η (fun n => Z η n S) (terminal η slim) :=
    ⟨fun _ => rfl,fun n => by
      by_cases hh : n%2=0
      · exact (hp n hh).ne'
      · exact (hn n (by omega)).ne,
      fun n => ⟨n,le_rfl,hf n⟩,hA',hU'⟩
  exact ⟨slim,hslim,hTo,hf,(endpoint_spec h.eta_pos hTo).symm,hS,hB⟩

#print axioms physical_forever_terminal


end MAIS.CoinLine.ParityChart
