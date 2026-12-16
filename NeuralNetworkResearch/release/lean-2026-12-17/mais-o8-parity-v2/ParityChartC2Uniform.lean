import ParityChartC2Derivative

/-! # Actual C.2 small-step/then-small-radius affine estimates, uniformly on a compact box. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def affinePair (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (y : ℝ × Plane) :=
  ((qRay y.1)^2)⁻¹ • (y.2+fixedGradient b m-qRay y.1 • fixedGradient b Length827Bridge.full)

def affineDerivative (s : ℝ) : Plane →L[ℝ] Plane :=
  ((qRay s)^2)⁻¹ • ContinuousLinearMap.id ℝ Plane

theorem orthoPair_original_compact {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) (m : Choice) {K : Set (ℝ × Plane)} (hK : IsCompact K)
    {cap : ℝ} (hs : ∀ y ∈ K, 0 < qRay y.1 ∧ qRay y.1 ^ 2 < cap)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ η in 𝓝 (0:ℝ), 0 < η →
      ∃ A ≥ 0, ∀ᶠ r in 𝓝 (0:ℝ), ∀ y ∈ K,
        0 < rate η b m 1 (r,y) ∧
        0 < rate η b Length827Bridge.full (-1) (orthoStep η b m 1 (r,y)) ∧
        pairRate η b m (r,y) < cap ∧
        |(orthoPair η b m (r,y)).2.1-y.1| ≤ A*r^2 ∧
        dist (pairPlane η b m (r,y)) (affinePair b m y) < ε ∧
        ‖transverseD (pairPlane η b m) (r,y)-affineDerivative y.1‖ < ε := by
  have hε : 0 < ε/2 := by positivity
  filter_upwards [ideal_rates_small_step b m hK hs,
    ideal_pair_small_step_C1 b m hK (fun y hy => (hs y hy).1) hε] with η hRates hIdeal
  intro hη
  have h₁ (y : ℝ × Plane) (hy : y ∈ K) : 0 < rate η b m 1 (0,y) := by
    rw [show ((0:ℝ),y) = (0,y.1,y.2) from rfl,idealRate_eq hη hb]
    exact (hRates y hy).1
  have h₂ (y : ℝ × Plane) (hy : y ∈ K) :
      0 < rate η b Length827Bridge.full (-1) (orthoStep η b m 1 (0,y)) := by
    rw [show ((0:ℝ),y) = (0,y.1,y.2) from rfl,orthoStep_zero hη hb,idealRate_eq hη hb]
    exact (hRates y hy).2.1
  have hc (y : ℝ × Plane) (hy : y ∈ K) : pairRate η b m (0,y) < cap := by
    rw [show ((0:ℝ),y) = (0,y.1,y.2) from rfl,pairRate,idealRate_eq hη hb,orthoStep_zero hη hb,
      idealRate_eq hη hb]
    exact (hRates y hy).2.2
  obtain ⟨A,hA,hU⟩ := pair_radius_drift hK h₁ h₂ hc
  refine ⟨A,hA,?_⟩
  filter_upwards [hU,pair_uniform_at_zero hK (fun y hy => (h₁ y hy).ne')
    (fun y hy => (h₂ y hy).ne') hε] with r hu hd y hy
  obtain ⟨h₁',h₂',hR,hB⟩ := hu y hy
  refine ⟨h₁',h₂',hR,hB,?_,?_⟩
  · have hzero : pairPlane η b m (0,y) = idealPair b m (η,y) := by
      rw [show ((0:ℝ),y) = (0,y.1,y.2) from rfl,pairPlane,pair_at_zero hη hb]
      rfl
    have hA' : idealPair b m (0,y) = affinePair b m y :=
      ideal_small_step_limit b m (hs y hy).1.ne' y.2
    have htri := dist_triangle (pairPlane η b m (r,y)) (idealPair b m (η,y)) (affinePair b m y)
    have h₃ := (hIdeal y hy).1
    rw [hA'] at h₃
    have h₄ := (hd y hy).1
    rw [hzero] at h₄
    linarith
  · have hz := actual_ideal_transverse_eq hη hb m y.1 y.2 (hRates y hy).1 (hRates y hy).2.1
    have hf := ideal_partial_affine b m (hs y hy).1.ne' y.2
    have hd₁ := (transverseD_norm_le (pairPlane η b m) (r,y) (0,y)).trans_lt ((hd y hy).2)
    have hd₂ := (transverseD_norm_le (idealPair b m) (η,y) (0,y)).trans_lt ((hIdeal y hy).2)
    rw [show ((0:ℝ),y) = (0,y.1,y.2) from rfl,hz] at hd₁
    rw [show ((0:ℝ),y) = (0,y.1,y.2) from rfl,hf] at hd₂
    have ht := dist_triangle (transverseD (pairPlane η b m) (r,y))
      (transverseD (idealPair b m) (η,y)) (affineDerivative y.1)
    simp only [dist_eq_norm] at ht
    unfold affineDerivative at ht ⊢
    linarith

#print axioms orthoPair_original_compact


end MAIS.CoinLine.ParityChart
