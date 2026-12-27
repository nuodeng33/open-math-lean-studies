import SevenQMixtureMeasurable
open MeasureTheory Set
open scoped BigOperators ENNReal Interval
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000

def sevenKGrid (k:ℕ) : ℝ := (k:ℝ)/2880

def actualParamMixture (n k:ℕ) (σ sγ sΔ t κ:ℝ) : ℝ :=
  actualQMixture n k σ (sγ*t^2) (sΔ*t*κ)

def actualCellLowerMass (n k:ℕ) : ℝ :=
  (∑ m∈Finset.range 24,scaleNat U (cell n (m+1) k).2)/24 +
    2*scaleNat U (cell n 24 k).1

attribute [local irreducible] actualQMixture

theorem actualParamMixture_joint (n k:ℕ) (σ sγ sΔ:ℝ) :
    Measurable (fun p:ℝ×ℝ=>actualParamMixture n k σ sγ sΔ p.1 p.2) := by
  have h : Measurable (fun p:ℝ×ℝ=>(σ,sγ*p.1^2,sΔ*p.1*p.2)) := by fun_prop
  have hh := (actualQMixture_joint n k).comp h
  change Measurable (fun p:ℝ×ℝ=>actualQMixture n k σ (sγ*p.1^2) (sΔ*p.1*p.2)) at hh
  unfold actualParamMixture
  exact hh

theorem actualParamMixture_integrable (n k:ℕ) (σ sγ sΔ t l u:ℝ) (hlu:l≤u) :
    IntervalIntegrable (fun κ=>actualParamMixture n k σ sγ sΔ t κ) volume l u := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlu]
  have hf : Measurable (fun κ=>actualParamMixture n k σ sγ sΔ t κ) := by
    have hh := (actualParamMixture_joint n k σ sγ sΔ).comp
      (by fun_prop:Measurable (fun κ:ℝ=>(t,κ)))
    change Measurable (fun κ=>actualParamMixture n k σ sγ sΔ t κ) at hh
    exact hh
  apply IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    hf.aestronglyMeasurable 812
  filter_upwards with κ
  change ‖actualParamMixture n k σ sγ sΔ t κ‖≤812
  have h:=actualQMixture_range n k σ (sγ*t^2) (sΔ*t*κ)
  unfold actualParamMixture
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

/-- Integrating an actual k-cell gives the literal certified original
P/G expression times exactly 1/2880, uniformly for all three signs. -/
theorem actualKBin_lower (n k:ℕ) (σ sγ sΔ t:ℝ)
    (hσ:|σ| = 1) (hγ:|sγ| = 1) (hΔ:|sΔ| = 1)
    (ht0:0≤t) (ht:t≤(A:ℝ)*n/B) :
    actualCellLowerMass n k/2880 ≤
      ∫ κ in sevenKGrid k..sevenKGrid (k+1),actualParamMixture n k σ sγ sΔ t κ := by
  have hlu:sevenKGrid k≤sevenKGrid (k+1):=by unfold sevenKGrid;push_cast;linarith
  have hI:=actualParamMixture_integrable n k σ sγ sΔ t _ _ hlu
  have hb:=intervalIntegral.integral_mono_on (μ:=volume) hlu
    (intervalIntegrable_const (c:=actualCellLowerMass n k)) hI (by
      intro κ hκ
      have hk0:0≤κ := (show 0≤sevenKGrid k by unfold sevenKGrid; positivity).trans hκ.1
      have hku:κ≤((k:ℝ)+1)/2880 := by simpa [sevenKGrid,Nat.cast_add,Nat.cast_one] using hκ.2
      have hγ':|sγ*t^2|=t^2:=by rw [abs_mul,hγ,one_mul,abs_of_nonneg (sq_nonneg t)]
      have hΔ':|sΔ*t*κ|=t*κ:=by rw [abs_mul,abs_mul,hΔ,one_mul,abs_of_nonneg ht0,abs_of_nonneg hk0]
      exact actualQMixture_lower n k σ (sγ*t^2) (sΔ*t*κ) t κ hσ hγ' hΔ' ht0 ht hk0 hku)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hb
  have he: (sevenKGrid (k+1)-sevenKGrid k)*actualCellLowerMass n k=
      actualCellLowerMass n k/2880 := by unfold sevenKGrid;push_cast;ring
  rw [he] at hb
  exact hb

theorem actualKBin_failure_upper (n k:ℕ) (σ sγ sΔ t:ℝ)
    (hσ:|σ| = 1) (hγ:|sγ| = 1) (hΔ:|sΔ| = 1)
    (ht0:0≤t) (ht:t≤(A:ℝ)*n/B) :
    (∫ κ in sevenKGrid k..sevenKGrid (k+1),812-actualParamMixture n k σ sγ sΔ t κ) ≤
      (812-actualCellLowerMass n k)/2880 := by
  have hlu:sevenKGrid k≤sevenKGrid (k+1):=by unfold sevenKGrid;push_cast;linarith
  have hI:=actualParamMixture_integrable n k σ sγ sΔ t _ _ hlu
  have hb:=actualKBin_lower n k σ sγ sΔ t hσ hγ hΔ ht0 ht
  rw [intervalIntegral.integral_sub intervalIntegrable_const hI,intervalIntegral.integral_const,smul_eq_mul]
  have he:(sevenKGrid (k+1)-sevenKGrid k)*(812:ℝ)=812/2880:=by unfold sevenKGrid;push_cast;ring
  rw [he,sub_div]
  exact sub_le_sub_left hb _

#print axioms actualParamMixture_joint
#print axioms actualKBin_lower
#print axioms actualKBin_failure_upper
end
end ChapterSixVolume
