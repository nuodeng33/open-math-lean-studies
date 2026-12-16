import ParityChartC2
import Mathlib.Analysis.Calculus.MeanValue

/-! # A perturbative inverse on the entire box, not on guard-selected subsets. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def affineResidual (f : E → E) (lam : ℝ) (b : E) (x : E) :=
  f x-(lam • x+b)

theorem affine_lower_lip {f : E → E} {lam ε : ℝ} {b : E} {B : Set E} (hlam : 0 ≤ lam)
    (hlip : ∀ x ∈ B, ∀ y ∈ B, dist (affineResidual f lam b x) (affineResidual f lam b y) ≤ ε*dist x y)
    {x y : E} (hx : x ∈ B) (hy : y ∈ B) :
    (lam-ε)*dist x y ≤ dist (f x) (f y) := by
  have hr := hlip x hx y hy
  have h : lam • (x-y) = (f x-f y)-(affineResidual f lam b x-affineResidual f lam b y) := by
    simp only [affineResidual,smul_sub]
    abel
  have ht := norm_sub_le (f x-f y) (affineResidual f lam b x-affineResidual f lam b y)
  rw [←h,norm_smul,Real.norm_eq_abs,abs_of_nonneg hlam] at ht
  simp only [dist_eq_norm] at hr ⊢
  linarith

theorem affine_inverse_compact {f : E → E} {lam ε e : ℝ} {b : E} {B : Set E}
    (hB : IsCompact B) {y : E} (hy : y ∈ B)
    (hlam : 0 < lam) (he : ε < lam)
    (hv : ∀ x ∈ B, ‖affineResidual f lam b x‖ ≤ e)
    (hlip : ∀ x ∈ B, ∀ z ∈ B,
      dist (affineResidual f lam b x) (affineResidual f lam b z) ≤ ε*dist x z)
    (hm : Metric.closedBall (lam⁻¹ • (y-b)) (lam⁻¹*e) ⊆ B) :
    ∃! x : E, x ∈ B ∧ f x = y := by
  let T : E → E := fun x => lam⁻¹ • (y-b)-lam⁻¹ • affineResidual f lam b x
  have hMap : MapsTo T B B := by
    intro x hx
    apply hm
    rw [Metric.mem_closedBall,dist_eq_norm]
    dsimp only [T]
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hlam)]
    exact mul_le_mul_of_nonneg_left (hv x hx) (inv_nonneg.mpr hlam.le)
  have hLip (x) (hx : x ∈ B) (z) (hz : z ∈ B) :
      dist (T x) (T z) ≤ (lam⁻¹*ε)*dist x z := by
    simp only [T,dist_eq_norm] at *
    rw [show lam⁻¹ • (y-b)-lam⁻¹ • affineResidual f lam b x-(lam⁻¹ • (y-b)-lam⁻¹ • affineResidual f lam b z) =
      -(lam⁻¹ • (affineResidual f lam b x-affineResidual f lam b z)) by simp only [smul_sub,neg_sub]; abel]
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hlam),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlip x hx z hz) (inv_nonneg.mpr hlam.le)
  have hnn : 0 ≤ max (lam⁻¹*ε) 0 := le_max_right _ _
  have hC : ContinuousOn T B := by
    apply (LipschitzOnWith.of_dist_le_mul (K := ⟨_,hnn⟩) ?_).continuousOn
    intro x hx z hz
    exact (hLip x hx z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  have hCdist : ContinuousOn (fun x => dist x (T x)) B := by
    intro x hx
    exact continuousAt_id.continuousWithinAt.dist (hC x hx)
  obtain ⟨x,hx,hmin⟩ := hB.exists_isMinOn ⟨y,hy⟩ hCdist
  have hcontr : lam⁻¹*ε < 1 := by
    rw [←div_eq_inv_mul,div_lt_one hlam]
    exact he
  have hStep := hLip x hx (T x) (hMap hx)
  have hmin' : dist x (T x) ≤ dist (T x) (T (T x)) := hmin (hMap hx)
  have hzero : T x = x := by
    apply dist_eq_zero.mp
    rw [dist_comm]
    nlinarith [dist_nonneg (x:=x) (y:=T x)]
  have heq : lam • T x = lam • x+(y-f x) := by
    dsimp only [T]
    rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ hlam.ne',one_smul,one_smul,affineResidual]
    abel
  have hy' : f x=y := by
    rw [hzero,left_eq_add] at heq
    exact sub_eq_zero.mp heq |>.symm
  refine ⟨x,⟨hx,hy'⟩,?_⟩
  rintro z ⟨hz,hzf⟩
  have ht := affine_lower_lip hlam.le hlip hz hx
  rw [hy',hzf,dist_self] at ht
  exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right ht (sub_pos.mpr he)) dist_nonneg)

#print axioms affine_lower_lip
#print axioms affine_inverse_compact


end MAIS.CoinLine.ParityChart
