import ParityChartFrozenForm
import Mathlib.Analysis.Normed.Module.Convex
/-! # Positive signed derivative on a compact segment extends to an injective tube. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem signed_tube {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → H} {D : H → H →L[ℝ] H} {U : Set H} (hU : Convex ℝ U) (hk : IsCompact U)
    (hD : Continuous D) (hF : ∀ x, HasFDerivAt F (D x) x) (J : H →L[ℝ] H)
    {q : ℝ} (hq : 0 < q) (hco : ∀ x ∈ U, ∀ z, q*‖z‖^2 ≤ ⟪z,J (D x z)⟫) :
    ∃ δ > 0, Set.InjOn F (Metric.thickening δ U) := by
  let e := q/(2*(1+‖J‖))
  have he : 0 < e := by unfold e; positivity
  let O := ⋃ y : U, D ⁻¹' Metric.ball (D y) e
  have ho : IsOpen O := isOpen_iUnion fun _ => Metric.isOpen_ball.preimage hD
  have hu : U ⊆ O := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self he⟩
  obtain ⟨δ,hδ,hN⟩ := hk.exists_thickening_subset_open ho hu
  refine ⟨δ,hδ,injective_of_signed_derivative (hU.thickening δ) hF J ?_⟩
  intro x hx z hz
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hN hx)
  have hdist : ‖D x-D y‖ < e := by
    change D x ∈ Metric.ball (D y) e at hy
    simpa only [Metric.mem_ball,dist_eq_norm] using hy
  have hz' := norm_pos_iff.mpr hz
  have hh : |⟪z,J ((D x-D y) z)⟫| ≤ ‖z‖*(‖J‖*(‖D x-D y‖*‖z‖)) :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
      ((J.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((D x-D y).le_opNorm z) (norm_nonneg _))) (norm_nonneg _))
  have hq' : ‖J‖*e ≤ q/2 := by
    unfold e
    rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0<2*(1+‖J‖))]
    nlinarith only [hq]
  have hb : ‖z‖*(‖J‖*(‖D x-D y‖*‖z‖)) ≤ (q/2)*‖z‖^2 := by
    have hm := (mul_le_mul_of_nonneg_left hdist.le (norm_nonneg J)).trans hq'
    nlinarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg ‖z‖)]
  simp only [ContinuousLinearMap.sub_apply,map_sub,inner_sub_right] at hh
  have hh' := (abs_le.mp (hh.trans hb)).1
  have hold := hco y y.2 z
  nlinarith only [hh', hold, mul_pos hq (sq_pos_of_pos hz')]

#print axioms signed_tube


end MAIS.CoinLine.ParityChart
