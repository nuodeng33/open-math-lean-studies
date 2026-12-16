import ParityChartPolyWords

/-! Exact chain rule for inverse Jacobians of the original projective words. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem proj_comp_loc {M N : HMatrix} {x : Plane}
    (hd : projDen N x ≠ 0) (he : projDen M (projMap N x) ≠ 0) :
    projMap (M.comp N)=ᶠ[𝓝 x] projMap M ∘ projMap N := by
  have hn := (projDen_cont N).continuousAt.eventually_ne hd
  have hm := (((projDen_cont M).continuousAt).comp (proj_analytic N hd).continuousAt).eventually_ne he
  filter_upwards [hn,hm] with y hy hy'
  exact proj_comp_map hy hy'

theorem proj_comp_fderiv {M N : HMatrix} {x : Plane}
    (hd : projDen N x ≠ 0) (he : projDen M (projMap N x) ≠ 0) :
    fderiv ℝ (projMap (M.comp N)) x =
      (fderiv ℝ (projMap M) (projMap N x)).comp (fderiv ℝ (projMap N) x) := by
  exact ((((proj_analytic M he).differentiableAt.hasFDerivAt).comp x
    (proj_analytic N hd).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
    (proj_comp_loc hd he)).fderiv

namespace WeakBlocks
variable {ι : Type} [Fintype ι] (Q : WeakBlocks ι)

def wordMove (w : List ι) := projMap (Q.wordMat w).toContinuousLinearMap
def wordInv (w : List ι) := projMap (Q.wordMat w).symm.toContinuousLinearMap
def wordJac (w : List ι) (x : Plane) := |(fderiv ℝ (Q.wordInv w) (Q.wordMove w x)).det|
def oneJac (a : ι) (x : Plane) :=
  |(fderiv ℝ (projMap (Q.mat a).symm.toContinuousLinearMap) (Q.move a x)).det|

theorem wordJac_nil (x : Plane) : Q.wordJac [] x=1 := by
  have h : Q.wordInv []=id := by
    funext x
    simp [wordInv,wordMat,projMap,projDen,projNum,hpoint]
  rw [wordJac,h,fderiv_id]
  change |LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane)|=1
  rw [LinearMap.det_id,abs_one]

theorem wordJac_cons (a : ι) (w : List ι) {x : Plane} (hx : x∈Q.wordCell (a::w)) :
    Q.wordJac (a::w) x=Q.oneJac a x * Q.wordJac w (Q.move a x) := by
  let M := Q.mat a
  let N := Q.wordMat w
  let v := Q.move a x
  let t := Q.wordMove w v
  have hm : projDen M.toContinuousLinearMap x ≠ 0 := (Q.positive a x hx.1).ne'
  have hn : projDen N.toContinuousLinearMap v ≠ 0 := (Q.wordMat_pos w _ hx.2).ne'
  have hnt : projDen N.symm.toContinuousLinearMap t ≠ 0 := by
    change projDen N.symm.toContinuousLinearMap (projMap N.toContinuousLinearMap v) ≠ 0
    rw [projDen_inverse N hn]; exact inv_ne_zero hn
  have hI : projMap N.symm.toContinuousLinearMap t=v := proj_inverse N hn
  have hmt : projDen M.symm.toContinuousLinearMap (projMap N.symm.toContinuousLinearMap t) ≠ 0 := by
    rw [hI]
    change projDen M.symm.toContinuousLinearMap (projMap M.toContinuousLinearMap x) ≠ 0
    rw [projDen_inverse M hm]; exact inv_ne_zero hm
  have hp : Q.wordMove (a::w) x=t := Q.wordMat_map_cons a w hx
  rw [wordJac,hp]
  change |(fderiv ℝ (projMap (M.symm.toContinuousLinearMap.comp N.symm.toContinuousLinearMap)) t).det|=_
  rw [proj_comp_fderiv hnt hmt,hI]
  change |LinearMap.det ((fderiv ℝ (projMap M.symm.toContinuousLinearMap) v).toLinearMap.comp
    (fderiv ℝ (projMap N.symm.toContinuousLinearMap) t).toLinearMap)|=_
  rw [LinearMap.det_comp,abs_mul]
  rfl

theorem wordJac_bounds {l u : ℝ} (hl : 0≤l) (hu : 0≤u)
    (hj : ∀ a x, x∈Q.cell a → l≤Q.oneJac a x ∧ Q.oneJac a x≤u)
    (w : List ι) {x : Plane} (hx : x∈Q.wordCell w) :
    l^w.length≤Q.wordJac w x ∧ Q.wordJac w x≤u^w.length := by
  induction w generalizing x with
  | nil => simp [Q.wordJac_nil]
  | cons a w IH =>
    obtain ⟨h₁,h₂⟩ := hj a x hx.1
    obtain ⟨h₃,h₄⟩ := IH hx.2
    rw [Q.wordJac_cons _ _ hx,List.length_cons,pow_succ,pow_succ,mul_comm (l^w.length),
      mul_comm (u^w.length)]
    exact ⟨mul_le_mul h₁ h₃ (pow_nonneg hl _) (hl.trans h₁),
      mul_le_mul h₂ h₄ (abs_nonneg _) hu⟩

theorem folded_jac_bounds {l u : ℝ} (hl : 0≤l) (hu : 0≤u)
    (hj : ∀ a x, x∈Q.cell a → l≤Q.oneJac a x ∧ Q.oneJac a x≤u)
    {k : ℕ} (w : Fin k → ι) {x : Plane} (hx : x∈(Q.folded k).cell w) :
    l^k≤(Q.folded k).J w ((Q.folded k).F w x) ∧
      (Q.folded k).J w ((Q.folded k).F w x)≤u^k := by
  simpa [folded,wordJac,wordInv,wordMove] using Q.wordJac_bounds hl hu hj (List.ofFn w) hx

end WeakBlocks
#print axioms WeakBlocks.wordJac_cons
#print axioms WeakBlocks.folded_jac_bounds


end MAIS.CoinLine.ParityChart
