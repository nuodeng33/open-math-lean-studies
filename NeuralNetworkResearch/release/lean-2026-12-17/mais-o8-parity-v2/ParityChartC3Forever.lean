import ParityChartC3Follows
import ParityChartC3Geom

/-! # Every finitely surviving start has an actual bounded even trajectory.
No choice of a coherent infinite symbolic history is needed. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

theorem evenChart_zero {η r : ℝ} (hη : 0<η) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (hr : 0<r) (v : Base) : evenChart η b r v 0 = (r,v) := by
  unfold evenChart
  simp only [mul_zero,show Z η 0 (initial η b (r,v)) = initial η b (r,v) from rfl,
    initial,MeasurableEquiv.apply_symm_apply]
  exact unchart_chart hη b hr

theorem physical_forever_stage {ι : Type} [Fintype ι] {η r : ℝ}
    {b : OrthonormalBasis (Fin 3) ℝ E3} {D : Dynamics ι} {P : Guard ι} {mask : ι → Choice}
    (h : PhysicalHistory η b D P mask) (hr : 0<r) {v : Base} (hv : v∈forever D P r) (n : ℕ) :
    let u := evenChart η b r v n
    0<u.1 ∧ u∈slab D ∧
      Z η (2*n) (initial η b (r,v))=rowEq.symm (signedRow η b 1 u) ∧
      ∃ a, P a u ∧ evenChart η b r v (n+1)=History.image D a u := by
  obtain ⟨w,hw,hkeep⟩ := Set.mem_iInter.mp hv (n+1)
  let i : Fin (n+1) := Fin.last n
  have hi : i.val=n := rfl
  have hU : evenChart η b r v n = History.run D w r v i.castSucc :=
    physicalHistory_even_eq h hr w v hw hkeep i.castSucc
  have hV : evenChart η b r v (n+1) = History.run D w r v i.succ :=
    physicalHistory_even_eq h hr w v hw hkeep i.succ
  obtain ⟨hR,hE⟩ := physicalHistory_run h hr w v hw hkeep i.castSucc
  dsimp only
  rw [hU,hV]
  exact ⟨hR,hw _,hE,w i,hkeep i (Nat.zero_le _),History.run_succ ..⟩

theorem physical_forever_longitude {ι : Type} [Fintype ι] {η r : ℝ}
    {b : OrthonormalBasis (Fin 3) ℝ E3} {D : Dynamics ι} {P : Guard ι} {mask : ι → Choice}
    (h : PhysicalHistory η b D P mask) (L : Local D) (hr : 0<r)
    {v : Base} (hv : v∈forever D P r) :
    let u := evenChart η b r v
    Tendsto (fun n => (u n).1) atTop (𝓝 0) ∧
      (∀ n, (u n).1≤r*D.ρ^n) ∧
      ∃ slim, Tendsto (fun n => (u n).2.1) atTop (𝓝 slim) ∧
        ∀ n, |(u n).2.1-slim|≤D.A*(r*D.ρ^n)^2 := by
  let u := evenChart η b r v
  have h₀ : u 0 = (r,v) := evenChart_zero h.eta_pos b hr v
  have hρq : 0<1-D.ρ^2 := by nlinarith [D.hρ,D.hρ1,sq_nonneg (1-D.ρ)]
  have hStage (n : ℕ) := physical_forever_stage h hr hv n
  have hr' (n : ℕ) : 0≤(u n).1 := (hStage n).1.le
  have hAmp (n : ℕ) : (u (n+1)).1≤D.ρ*(u n).1 := by
    obtain ⟨a,_,ha⟩ := (hStage n).2.2.2
    change u (n+1)=History.image D a (u n) at ha
    rw [ha,mul_comm]
    exact (L.rad_maps a (u n) (hStage n).2.1).2
  have hDrift (n : ℕ) : |(u (n+1)).2.1-(u n).2.1|≤ (D.A*(1-D.ρ^2))*(u n).1^2 := by
    obtain ⟨a,_,ha⟩ := (hStage n).2.2.2
    change u (n+1)=History.image D a (u n) at ha
    rw [ha,History.image]
    dsimp only
    rw [add_sub_cancel_left]
    exact L.drift_size a (u n) (hStage n).2.1
  obtain ⟨hb,hR,slim,hs,he⟩ := chart_geometric_limit (r:=fun n => (u n).1) (s:=fun n => (u n).2.1) D.hρ D.hρ1 (mul_nonneg D.hA hρq.le)
    hr' hAmp hDrift
  refine ⟨hR,fun n => by simpa only [h₀] using hb n,slim,hs,?_⟩
  intro n
  refine (he n).trans_eq ?_
  rw [h₀]
  dsimp only
  rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm n 2]
  field_simp [hρq.ne']
  <;> ring

#print axioms physical_forever_stage
#print axioms physical_forever_longitude


end MAIS.CoinLine.ParityChart
