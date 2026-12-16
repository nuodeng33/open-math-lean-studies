import ParityChartPolyForwardJac
import ParityChartPolyDistort
import ParityChartPolyLip

/-! The three genuine C.5 transfer estimates of the actual fixed-length
closed weak block, in the same units as the Appendix C.4 mesh estimates. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History

theorem actual_folded_block_estimates {η s : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {D : Dynamics (OpenMasks b)} (A : ActualGuardSlab η b D openChoice)
    (hs : s∈D.span) (hq : 0<qRay s) (hConv : Convex ℝ D.box)
    {L B H μ : ℝ} (hL : 0≤L) (hB : 0≤B) (hH : 0≤H) (hμ : 1<μ)
    (hlip : ∀ (a : OpenMasks b) (x : Plane), x∈D.box → ∀ y∈D.box,
      dist (D.F a (0,s,x)) (D.F a (0,s,y)) ≤ L*dist x y)
    (hexp : ∀ (a : OpenMasks b) (x : Plane), x∈D.box → ∀ y∈D.box,
      μ*dist x y ≤ dist (D.F a (0,s,x)) (D.F a (0,s,y)))
    (hpd : ∀ (a : OpenMasks b) (x : Plane), x∈D.box → (transverseD (idealPair b (openChoice a)) (η,s,x)).det ≠ 0)
    (hj : ∀ (a : OpenMasks b) (x : Plane), x∈D.box → |(transverseD (idealPair b (openChoice a)) (η,s,x)).det|⁻¹ ≤ B)
    (hlog : ∀ (a : OpenMasks b) (x : Plane), x∈D.box → ∀ y∈D.box,
      abs (log (abs (transverseD (idealPair b (openChoice a)) (η,s,x)).det) -
        log (abs (transverseD (idealPair b (openChoice a)) (η,s,y)).det)) ≤ H*dist x y)
    (k : ℕ) :
    let S := (actualWeakBlocks A hs hq hConv).folded k
    (∀ w x, x∈S.cell w → ∀ y∈S.cell w, dist (S.F w x) (S.F w y) ≤ L^k*dist x y) ∧
    (∀ w y, y∈S.F w '' (S.cell w) → S.J w y ≤ B^k) ∧
    (∀ w x, x∈S.cell w → ∀ y∈S.cell w,
      S.J w (S.F w x)*exp (H/(μ-1)*dist x y) ≤
        exp (H/(μ-1)*dist (S.F w x) (S.F w y))*S.J w (S.F w y)) := by
  let Q := actualWeakBlocks A hs hq hConv
  have he (a) (x : Plane) (hx : x∈Q.cell a) : Q.move a x=D.F a (0,s,x) :=
    actualIdeal_eq A hs hq a (Q.subset a hx)
  have hJ (a) (x : Plane) (hx : x∈Q.cell a) :
      Q.oneJac a x=|(transverseD (idealPair b (openChoice a)) (η,s,x)).det|⁻¹ :=
    actualWeak_oneJac A hs hq hConv a (Q.subset a hx)
  have hp (a) (x : Plane) (hx : x∈Q.cell a) : 0<Q.oneJac a x := by
    rw [hJ _ _ hx]
    exact inv_pos.mpr (abs_pos.mpr (hpd a x (Q.subset a hx)))
  refine ⟨?_,?_,?_⟩
  · intro w x hx y hy
    apply Q.folded_lipschitz hL _ w hx hy
    intro a u hu v hv
    rw [he _ _ hu,he _ _ hv]
    exact hlip a u (Q.subset a hu) v (Q.subset a hv)
  · intro w y hy
    obtain ⟨x,hx,hxy⟩ := hy
    rw [←hxy]
    apply (Q.folded_jac_bounds (l:=0) le_rfl hB _ w hx).2
    intro a x hx
    refine ⟨(hp a x hx).le,?_⟩
    rw [hJ a x hx]
    exact hj a x (Q.subset a hx)
  · intro w x hx y hy
    apply Q.folded_distort hμ hH _ hp _ w hx hy
    · intro a u hu v hv
      rw [he _ _ hu,he _ _ hv]
      exact hexp a u (Q.subset a hu) v (Q.subset a hv)
    · intro a u hu v hv
      rw [hJ _ _ hu,hJ _ _ hv,log_inv,log_inv,neg_sub_neg,abs_sub_comm]
      exact hlog a u (Q.subset a hu) v (Q.subset a hv)

#print axioms actual_folded_block_estimates


end MAIS.CoinLine.ParityChart
