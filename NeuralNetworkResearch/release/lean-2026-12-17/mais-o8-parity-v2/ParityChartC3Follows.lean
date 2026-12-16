import ParityChartC7FullInputs
import ParityChartC3Actual
import ParityHistBands

/-! # A guarded finite word follows the exact original even iterates.
The physical coordinate equality is uniform over all terminals and words. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

structure PhysicalHistory {ι : Type} (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (D : Dynamics ι) (P : Guard ι) (mask : ι → Choice) : Prop where
  eta_pos : 0<η
  axis_basis : b 0 = unitAxis
  image_eq : ∀ a, image D a=orthoPair η b (mask a)
  step : ∀ a z, z ∈ slab D → 0<z.1 → P a z →
    0<z.2.1 ∧ 0<rate η b (mask a) 1 z ∧
    0<(orthoStep η b (mask a) 1 z).2.1 ∧
    0<rate η b Length827Bridge.full (-1) (orthoStep η b (mask a) 1 z) ∧
    live L (signedRow η b 1 z).2=pattern (mask a) ∧
    live L (signedRow η b (-1) (orthoStep η b (mask a) 1 z)).2=pattern Length827Bridge.full

theorem initial_signedRow {η : ℝ} (hη : 0<η) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) (z : Box) :
    initial η b z = rowEq.symm (signedRow η b 1 z) := by
  rw [signedRow_pos hη hb,rowEq_symm_apply]
  rfl

theorem physicalHistory_run {ι : Type} {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {D : Dynamics ι} {P : Guard ι} {mask : ι → Choice}
    (h : PhysicalHistory η b D P mask)
    {r : ℝ} (hr : 0<r) {n : ℕ} (w : Fin n → ι) (v : Base)
    (hB : ∀ i, History.run D w r v i ∈ slab D) (hW : keep D P w r v 0) (i : Fin (n+1)) :
    0<(History.run D w r v i).1 ∧
      Z η (2*i.val) (initial η b (r,v)) = rowEq.symm (signedRow η b 1 (History.run D w r v i)) := by
  induction i using Fin.induction with
  | zero =>
    rw [run_zero]
    exact ⟨hr,initial_signedRow h.eta_pos h.axis_basis _⟩
  | succ i hi =>
    let z := History.run D w r v i.castSucc
    obtain ⟨hs,hq1,hs',hq2,hm,hm'⟩ := h.step (w i) z (hB i.castSucc) hi.1 (hW i (Nat.zero_le _))
    have hp := physical_pair h.eta_pos h.axis_basis hs (mask (w i)) hm hq1.ne' hs' hm' hq2.ne'
    have hple : Z η 2 (rowEq.symm (signedRow η b 1 z)) =
        rowEq.symm (signedRow η b 1 (orthoPair η b (mask (w i)) z)) := by
      apply rowEq.injective
      rw [rowEq_apply,ContinuousLinearEquiv.apply_symm_apply]
      exact hp
    rw [run_succ,h.image_eq (w i)]
    refine ⟨?_,?_⟩
    · rw [pair_normal_form]
      change 0<z.1*pairRate η b (mask (w i)) z
      exact mul_pos hi.1 (mul_pos hq1 hq2)
    · rw [Fin.val_succ,Nat.mul_succ,←reset η (initial η b (r,v)) (2*i.val) 2]
      have hh : Z η (2*i.val) (initial η b (r,v)) = rowEq.symm (signedRow η b 1 z) := hi.2
      rw [hh]
      exact hple

theorem physicalHistory_agrees {ι : Type} {η : ℝ}
    {b : OrthonormalBasis (Fin 3) ℝ E3} {D : Dynamics ι} {P : Guard ι} {mask : ι → Choice}
    (h : PhysicalHistory η b D P mask) {r : ℝ} (hr : 0<r) (n : ℕ)
    (w : Fin n → ι) (v : Base) (hB : ∀ i, History.run D w r v i ∈ slab D)
    (hW : keep D P w r v 0) :
    finiteLong η b n (r,v) = (History.term D w r v).1 := by
  obtain ⟨hR,hY⟩ := physicalHistory_run h hr w v hB hW (Fin.last n)
  have h' : Z η (2*n) (initial η b (r,v)) =
      rowEq.symm (signedRow η b 1 (History.run D w r v (Fin.last n))) := hY
  rw [finiteLong,h',rowEq_symm_apply,MeasurableEquiv.apply_symm_apply,
    signedRow_pos h.eta_pos h.axis_basis,unchart_chart h.eta_pos b hR]
  rfl

theorem physicalHistory_follows {ι : Type} [Fintype ι] {η : ℝ}
    {b : OrthonormalBasis (Fin 3) ℝ E3} {D : Dynamics ι} {P : Guard ι} {mask : ι → Choice}
    (h : PhysicalHistory η b D P mask) {r : ℝ} (hr : 0<r) (T : Set ℝ) (n : ℕ) :
    follows D P r T n (fun v => finiteLong η b n (r,v)) := by
  exact follows_of_agrees (fun n w v hv hk => physicalHistory_agrees h hr n w v hv hk)

def evenChart (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (r : ℝ) (v : Base) (n : ℕ) : Box :=
  unchart η b (unpack (Z η (2*n) (initial η b (r,v))))

theorem physicalHistory_even_eq {ι : Type} {η : ℝ}
    {b : OrthonormalBasis (Fin 3) ℝ E3} {D : Dynamics ι} {P : Guard ι} {mask : ι → Choice}
    (h : PhysicalHistory η b D P mask) {r : ℝ} (hr : 0<r) {n : ℕ} (w : Fin n → ι) (v : Base)
    (hB : ∀ i, History.run D w r v i ∈ slab D) (hW : keep D P w r v 0) (i : Fin (n+1)) :
    evenChart η b r v i.val = History.run D w r v i := by
  obtain ⟨hR,hY⟩ := physicalHistory_run h hr w v hB hW i
  rw [evenChart,hY,rowEq_symm_apply,MeasurableEquiv.apply_symm_apply,
    signedRow_pos h.eta_pos h.axis_basis,unchart_chart h.eta_pos b hR]

#print axioms physicalHistory_run
#print axioms physicalHistory_follows


end MAIS.CoinLine.ParityChart
