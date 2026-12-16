import ParityChartPolyWeak
import ParityChartPolyWords

/-! The closed weak cuts come from both original half-step masks;
they are used only after proving exact agreement with strict guards a.e. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern


section Actual
variable {η s : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {D : Dynamics (OpenMasks b)}

theorem actualIdealReady (A : ActualGuardSlab η b D openChoice) (hs : s∈D.span)
    (m : OpenMasks b) {x : Plane} (hx : x∈D.box) :
    0 < idealRate η b (openChoice m) 1 s x ∧
      0 < idealRate η b Length827Bridge.full (-1) s (idealStep η b (openChoice m) 1 s x) := by
  have h := A.rate m (0,s,x) ⟨⟨le_rfl,D.hR.le⟩,hs,hx⟩
  rw [idealRate_eq A.eta_pos A.axis_basis,orthoStep_zero A.eta_pos A.axis_basis,idealRate_eq A.eta_pos A.axis_basis] at h
  exact ⟨h.2.1,h.2.2.2⟩

theorem actualIdeal_eq (A : ActualGuardSlab η b D openChoice) (hs : s∈D.span)
    (hq : 0<qRay s) (m : OpenMasks b) {x : Plane} (hx : x∈D.box) :
    projMap (pairEquiv η b (openChoice m) hq).toContinuousLinearMap x = D.F m (0,s,x) := by
  obtain ⟨h₁,h₂⟩ := actualIdealReady A hs m hx
  rw [pairEquiv_map A.eta_pos A.axis_basis _ hq x h₁.ne' h₂.ne']
  exact (congrArg (fun z : History.Row => z.2.2) (congrFun (A.image_eq m) (0,s,x))).symm

def actualWeakCell (D : Dynamics (OpenMasks b)) (η : ℝ) (hq : 0<qRay s)
    (m : OpenMasks b) : Set Plane :=
  (D.box ∩ {x | weakGuard b (openChoice m) x}) ∩
    projMap (pairEquiv η b (openChoice m) hq).toContinuousLinearMap ⁻¹' D.box

def actualWeakBlocks (A : ActualGuardSlab η b D openChoice) (hs : s∈D.span)
    (hq : 0<qRay s) (hB : Convex ℝ D.box) : WeakBlocks (OpenMasks b) where
  box := D.box
  compact := D.compact
  convex := hB
  cell := actualWeakCell D η hq
  subset := fun _ _ h => h.1.1
  closed := by
    intro m
    have hC := D.compact.isClosed.inter (closed_linear_guards (weakCovectors b (openChoice m)))
    apply ContinuousOn.preimage_isClosed_of_isClosed _ hC D.compact.isClosed
    intro x hx
    obtain ⟨h₁,h₂⟩ := actualIdealReady A hs m hx.1
    have hpos : 0<projDen (pairEquiv η b (openChoice m) hq).toContinuousLinearMap x := by
      rw [pairEquiv_den b _ hq _ h₁.ne']; exact mul_pos h₁ h₂
    exact (proj_analytic _ hpos.ne').continuousAt.continuousWithinAt
  convexCell := by
    intro m
    apply proj_pullback_convex (hB.inter (convex_linear_guards _)) hB
    intro x hx
    obtain ⟨h₁,h₂⟩ := actualIdealReady A hs m hx.1
    rw [pairEquiv_den b _ hq _ h₁.ne'];exact mul_pos h₁ h₂
  unique := by
    filter_upwards [weakAgree_ae A.eta_pos A.axis_basis s] with x ha m n hm hn
    have hp := (ha m).mp hm.1.2
    have hq := (ha n).mp hn.1.2
    apply openChoice_tied_injective b
    ext i
    by_cases hi : H i=0
    · simp only [mem_filter,hi,and_true]
      exact (hp.1 i hi).trans (hq.1 i hi).symm
    · simp [hi]
  mat := fun m => pairEquiv η b (openChoice m) hq
  positive := by
    intro m x hx
    obtain ⟨h₁,h₂⟩ := actualIdealReady A hs m hx.1.1
    rw [pairEquiv_den b _ hq _ h₁.ne']; exact mul_pos h₁ h₂
  into := fun _ _ hx => hx.2

end Actual

#print axioms actualIdeal_eq
#print axioms actualWeakBlocks


end MAIS.CoinLine.ParityChart
