import SevenRadialLaw
open MeasureTheory Set
open scoped ENNReal BigOperators Interval
namespace ChapterSixVolume
noncomputable section

def anchorRadius {n:ℕ} (w:Fin (n+1)→ℕ) (y:Fin (n+1)→ℝ) : ℝ := |y 0|^((w 0:ℝ)⁻¹)
theorem anchorRadius_chart {n:ℕ} (w:Fin (n+1)→ℕ) (σ:ℝ) (hσ:|σ|=1) (hw:0<w 0) (x:Fin (n+1)→ℝ) (hx:0<x 0) : anchorRadius w (weightedChart w σ x)=x 0 := by
  unfold anchorRadius
  simp only [weightedChart,ite_true,abs_mul,hσ,one_mul,abs_of_nonneg (pow_nonneg hx.le _)]
  rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]
  rw [mul_inv_cancel₀ (by exact_mod_cast hw.ne'),Real.rpow_one]

theorem weightedChart_moment_product {n:ℕ} (w:Fin (n+1)→ℕ) (σ a:ℝ) (hσ:|σ|=1) (hw:0<w 0) (ha:0≤a)
    (S:Fin (n+1)→Set ℝ) (hS:∀i,MeasurableSet (S i)) (hz:S 0=Ioc 0 a) (m:ℕ) :
    (∫⁻ y in weightedChart w σ '' (univ.pi S), ENNReal.ofReal ((anchorRadius w y)^m)) = ENNReal.ofReal ((w 0:ℝ)*a^((∑ i,w i)+m)/((∑ i,w i)+m:ℕ))*∏ i:Fin n, volume (S i.succ) := by
  let s:=univ.pi S
  let W:ℕ:=∑ i,w i
  have hW:0<W:=lt_of_lt_of_le hw (Finset.single_le_sum (fun i _=>Nat.zero_le _) (Finset.mem_univ 0))
  have hs:MeasurableSet s:=MeasurableSet.univ_pi hS
  have hp:∀x∈s,0<x 0:=by intro x hx; have h:=(Set.mem_univ_pi.mp hx) 0; rw [hz] at h; exact h.1
  rw [weightedChart_lintegral w σ hσ hw hs hp]
  have he:∀ᵐ x ∂volume.restrict s, ENNReal.ofReal ((w 0:ℝ)*x 0^(W-1))*ENNReal.ofReal ((anchorRadius w (weightedChart w σ x))^m)=ENNReal.ofReal ((w 0:ℝ)*x 0^(W-1+m)) := by
    filter_upwards [self_mem_ae_restrict hs] with x hx
    have hx0 := hp x hx
    rw [anchorRadius_chart w σ hσ hw x hx0,←ENNReal.ofReal_mul (by positivity),pow_add]
    congr 1; ring
  rw [lintegral_congr_ae he]
  let mu:Fin (n+1)→Measure ℝ:=fun i=>volume.restrict (S i)
  have hm : volume.restrict s=Measure.pi mu := by
    change (Measure.pi fun _ : Fin (n+1)=>(volume:Measure ℝ)).restrict (univ.pi S)=_
    exact Measure.restrict_pi_pi (fun _ : Fin (n+1)=>(volume:Measure ℝ)) S
  rw [hm]
  let f:=fun t:ℝ=>ENNReal.ofReal ((w 0:ℝ)*t^(W-1+m))
  have hf:Measurable f:=by unfold f; fun_prop
  have hmp:=measurePreserving_piFinSuccAbove mu 0
  change (∫⁻ x,f (x 0) ∂Measure.pi mu)=_
  calc
    _ = ∫⁻ y:ℝ×(Fin n→ℝ),f y.1 ∂((mu 0).prod (Measure.pi fun i=>mu i.succ)) := by
      simpa [Fin.zero_succAbove,Function.comp_def] using hmp.lintegral_comp (hf.comp measurable_fst)
    _ = (∫⁻ t, f t ∂mu 0)*∏ i:Fin n,volume (S i.succ) := by
      have hmr:(∫⁻ t:(Fin n→ℝ),(1:ℝ≥0∞) ∂Measure.pi (fun i=>mu i.succ))=∏ i:Fin n,volume (S i.succ) := by
        rw [lintegral_const,one_mul,←Set.pi_univ,Measure.pi_pi];simp [mu]
      rw [←hmr,←lintegral_prod_mul hf.aemeasurable measurable_const.aemeasurable];simp
    _ = _ := by
      congr 1
      have hi:IntervalIntegrable (fun t:ℝ=>(w 0:ℝ)*t^(W-1+m)) volume 0 a := (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
      change (∫⁻ t,ENNReal.ofReal ((w 0:ℝ)*t^(W-1+m)) ∂volume.restrict (S 0))=_
      rw [hz,←ofReal_integral_eq_lintegral_ofReal hi.1]
      · rw [←intervalIntegral.integral_of_le ha,intervalIntegral.integral_const_mul,integral_pow]
        have hw':W-1+m+1=W+m:=by omega
        rw [hw',zero_pow (by omega : W+m≠0),sub_zero]
        congr 1
        have hc:((W-1+m:ℕ):ℝ)+1=((W+m:ℕ):ℝ):=by exact_mod_cast hw'
        rw [hc, mul_div_assoc]
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
        exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _)
#print axioms weightedChart_moment_product
end
end ChapterSixVolume
