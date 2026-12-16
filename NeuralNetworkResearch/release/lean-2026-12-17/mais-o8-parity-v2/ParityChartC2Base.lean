import ParityChartC2Compact
import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform derivative estimates for the radial and longitudinal base of C.2. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def pairRadMap (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (z : Box) :=
  z.1*pairRate η b m z

def pairDriftMap (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (z : Box) :=
  z.1^2*pairLongError η b m z

def readProj : Box →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × Plane)

theorem pairRadMap_analytic {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {m : Choice} {z : Box} (h : rate η b m 1 z ≠ 0) :
    AnalyticAt ℝ (pairRadMap η b m) z :=
  analyticAt_fst.mul (pairRate_analytic h)

theorem pairDriftMap_analytic {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {m : Choice} {z : Box} (h : rate η b m 1 z ≠ 0) :
    AnalyticAt ℝ (pairDriftMap η b m) z :=
  (analyticAt_fst.pow 2).mul (pairLongError_analytic h)

theorem pairRadMap_deriv_zero {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {m : Choice} {y : ℝ × Plane} (h : rate η b m 1 (0,y) ≠ 0) :
    fderiv ℝ (pairRadMap η b m) (0,y) = pairRate η b m (0,y) • readProj := by
  have hf : HasFDerivAt (fun z : Box => z.1) readProj (0,y) := hasFDerivAt_fst
  have hh := hf.fun_mul ((pairRate_analytic h).differentiableAt.hasFDerivAt)
  simpa only [pairRadMap,zero_smul,zero_add] using hh.fderiv

theorem pairDriftMap_deriv_zero {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    {m : Choice} {y : ℝ × Plane} (h : rate η b m 1 (0,y) ≠ 0) :
    fderiv ℝ (pairDriftMap η b m) (0,y) = 0 := by
  have hf : HasFDerivAt (fun z : Box => z.1) readProj (0,y) := hasFDerivAt_fst
  have hh := (hf.pow 2).fun_mul ((pairLongError_analytic h).differentiableAt.hasFDerivAt)
  simpa [pairDriftMap] using hh.fderiv

theorem pair_base_uniform_deriv {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3} {m : Choice}
    {K : Set (ℝ × Plane)} (hK : IsCompact K)
    (hq : ∀ y ∈ K, rate η b m 1 (0,y) ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ y ∈ K,
      ‖fderiv ℝ (pairRadMap η b m) (r,y)-pairRate η b m (0,y) • readProj‖ < ε ∧
      ‖fderiv ℝ (pairDriftMap η b m) (r,y)‖ < ε := by
  have hR (y : ℝ × Plane) (hy : y ∈ K) : ContinuousAt (fderiv ℝ (pairRadMap η b m)) (0,y) := by
    have hc : ContDiffAt ℝ 1 (pairRadMap η b m) (0,y) := (pairRadMap_analytic (hq y hy)).contDiffAt
    exact (hc.fderiv_right (m:=0) (by norm_num)).continuousAt
  have hS (y : ℝ × Plane) (hy : y ∈ K) : ContinuousAt (fderiv ℝ (pairDriftMap η b m)) (0,y) := by
    have hc : ContDiffAt ℝ 1 (pairDriftMap η b m) (0,y) :=
      (pairDriftMap_analytic (hq y hy)).contDiffAt
    exact (hc.fderiv_right (m:=0) (by norm_num)).continuousAt
  filter_upwards [uniform_compact_parameter hK hR he,uniform_compact_parameter hK hS he]
    with r hr hs y hy
  exact ⟨by simpa only [dist_eq_norm,pairRadMap_deriv_zero (hq y hy)] using hr y hy,
    by simpa only [dist_eq_norm,pairDriftMap_deriv_zero (hq y hy),sub_zero] using hs y hy⟩

theorem directional_mean_value {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : Convex ℝ S) {f : E → F} {D : E → E →L[ℝ] F}
    {u v : E} (hu : u ∈ S) (hv : v ∈ S)
    (hD : ∀ t ∈ S, HasFDerivAt f (D t) t) {C : ℝ}
    (hC : ∀ t ∈ S, ‖D t (v-u)‖ ≤ C) : dist (f v) (f u) ≤ C := by
  let g := (AffineMap.lineMap u v : ℝ → E)
  have hm : MapsTo g (Icc (0:ℝ) 1) S := hS.mapsTo_lineMap hu hv
  have hd : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (f ∘ g) (D (g t) (v-u)) (Icc 0 1) t := fun t ht =>
    (((hD _ (hm ht)).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap).hasDerivWithinAt)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' hd
    (fun t ht => hC _ (hm (Ico_subset_Icc_self ht)))
  simpa [g,dist_eq_norm] using hh

theorem actual_base_lipschitz {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3} {m : Choice}
    {B : Set Box} (hB : Convex ℝ B) {u v : Box} (hu : u ∈ B) (hv : v ∈ B)
    (h₁ : ∀ z ∈ B, rate η b m 1 z ≠ 0) {cap ε : ℝ}
    (hcap : ∀ z ∈ B, |pairRate η b m (0,z.2)| ≤ cap)
    (hr : ∀ z ∈ B, ‖fderiv ℝ (pairRadMap η b m) z-pairRate η b m (0,z.2) • readProj‖ ≤ ε)
    (hs : ∀ z ∈ B, ‖fderiv ℝ (pairDriftMap η b m) z‖ ≤ ε) :
    dist (pairRadMap η b m v) (pairRadMap η b m u) ≤ cap*dist v.1 u.1+ε*dist v u ∧
    dist (pairDriftMap η b m v) (pairDriftMap η b m u) ≤ ε*dist v u := by
  refine ⟨directional_mean_value hB hu hv
      (fun z hz => (pairRadMap_analytic (h₁ z hz)).differentiableAt.hasFDerivAt) ?_,
    directional_mean_value hB hu hv
      (fun z hz => (pairDriftMap_analytic (h₁ z hz)).differentiableAt.hasFDerivAt) ?_⟩
  · intro z hz
    let d := fderiv ℝ (pairRadMap η b m) z
    let p := pairRate η b m (0,z.2) • readProj
    have heq : d (v-u) = p (v-u)+(d-p) (v-u) := by
      simp only [ContinuousLinearMap.sub_apply]
      ring
    rw [show fderiv ℝ (pairRadMap η b m) z = d from rfl,heq]
    apply (norm_add_le _ _).trans
    have hpn : ‖p (v-u)‖ ≤ cap*dist v.1 u.1 := by
      change ‖pairRate η b m (0,z.2) * (v.1-u.1)‖ ≤ _
      simp only [Real.norm_eq_abs,abs_mul,Real.dist_eq]
      exact mul_le_mul_of_nonneg_right (hcap z hz) (abs_nonneg _)
    refine add_le_add hpn ?_
    rw [dist_eq_norm]
    exact ContinuousLinearMap.le_of_opNorm_le _ (hr z hz) _
  · intro z hz
    rw [dist_eq_norm]
    exact ContinuousLinearMap.le_of_opNorm_le _ (hs z hz) _

#print axioms pair_base_uniform_deriv
#print axioms actual_base_lipschitz


end MAIS.CoinLine.ParityChart
