import ParityJac
import FiniteLaws
/-! # The actual input row and the Euclidean derivative are coordinates of the same map. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Mixed

def rowEq : State ≃L[ℝ] Row := (LinearEquiv.funUnique (Fin 1) ℝ Row).toContinuousLinearEquiv

theorem rowEq_apply (S : State) : rowEq S = unpack S := rfl
theorem rowEq_symm_apply (r : Row) : rowEq.symm r = unpack.symm r := rfl

def frozenRow (η : ℝ) (M : Finset Site) : Row → Row :=
  rowEq ∘ Frozen.F η M ∘ rowEq.symm

def rowDeriv (η : ℝ) (M : Finset Site) (r : Row) : Row →L[ℝ] Row :=
  rowEq.toContinuousLinearMap.comp
    ((Frozen.D η M (rowEq.symm r)).comp rowEq.symm.toContinuousLinearMap)

theorem frozenRow_hasDeriv (η : ℝ) (M : Finset Site) (r : Row) :
    HasFDerivAt (frozenRow η M) (rowDeriv η M r) r := by
  have hA : AnalyticOnNhd ℝ (Frozen.F η M) univ := by
    unfold Frozen.F
    exact MAIS.Smooth.batch_analytic (Chamber.margin_analytic x label (Frozen.K M)) _
  have hf := ((hA (rowEq.symm r) (mem_univ _)).differentiableAt).hasFDerivAt
  exact rowEq.hasFDerivAt.comp r (hf.comp r rowEq.symm.hasFDerivAt)

theorem rowDeriv_det_state {η : ℝ} {M : Finset Site} (S : State) :
    (rowDeriv η M (unpack S)).det = (Frozen.D η M S).det := by
  rw [←rowEq_apply,rowDeriv,ContinuousLinearEquiv.symm_apply_apply]
  exact LinearMap.det_conj (Frozen.D η M S).toLinearMap rowEq.toLinearEquiv

theorem step_of_mask (η : ℝ) (S : State) (M : Finset Site)
    (h : live L (u S) = M) : update L eps η S = Frozen.F η M S := by
  have hh : Chamber.actual (x (L:=L)) S = Frozen.K M := by
    funext i
    rw [Subsingleton.elim i (0:Fin 1)]
    exact h
  rw [full_step,hh]
  rfl

theorem frozenRow_step {η : ℝ} {M : Finset Site} {S : State} (hM : live L (u S) = M) :
    frozenRow η M (unpack S) = unpack (Z η 1 S) := by
  unfold frozenRow
  simp only [Function.comp_apply,←rowEq_apply,ContinuousLinearEquiv.symm_apply_apply]
  rw [←step_of_mask η S M hM]
  rfl

#print axioms frozenRow_hasDeriv
#print axioms rowDeriv_det_state


end MAIS.CoinLine.ParityChart
