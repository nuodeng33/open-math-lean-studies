import SevenRadialMoment
open MeasureTheory Set
open scoped ENNReal BigOperators Interval
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- The actual normalized non-anchor direction of a physical coefficient
vector, in the same coordinate order as the weighted chart. -/
def normalizedTail {n:ℕ} (w:Fin (n+1)→ℕ) (y:Fin (n+1)→ℝ) : Fin n→ℝ :=
  fun i=>y i.succ/(anchorRadius w y)^w i.succ

theorem normalizedTail_chart {n:ℕ} (w:Fin (n+1)→ℕ) (σ:ℝ)
    (hσ:|σ|=1) (hw:0<w 0) (x:Fin (n+1)→ℝ) (hx:0<x 0) :
    normalizedTail w (weightedChart w σ x)=fun i=>x i.succ := by
  funext i
  unfold normalizedTail
  rw [anchorRadius_chart w σ hσ hw x hx]
  simp only [weightedChart,Fin.succ_ne_zero,ite_false]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hx.ne')

/-- Actual directional integration under the change of variables, for
any measurable directional event/function, not merely product rectangles.
The radius moment and independent product-coordinate measure factor arise
from the original weighted derivative and the exact original normalization. -/
theorem weightedChart_direction_moment {n:ℕ} (w:Fin (n+1)→ℕ) (σ a:ℝ)
    (hσ:|σ|=1) (hw:0<w 0) (ha:0≤a)
    (S:Fin (n+1)→Set ℝ) (hS:∀ i,MeasurableSet (S i)) (hz:S 0=Ioc 0 a)
    (m:ℕ) (f:(Fin n→ℝ)→ℝ≥0∞) (hf:Measurable f) :
    (∫⁻ y in weightedChart w σ '' (univ.pi S),
        ENNReal.ofReal ((anchorRadius w y)^m)*f (normalizedTail w y)) =
      ENNReal.ofReal ((w 0:ℝ)*a^((∑ i,w i)+m)/((∑ i,w i)+m:ℕ)) *
        ∫⁻ z, f z ∂Measure.pi (fun i:Fin n=>volume.restrict (S i.succ)) := by
  let s:=univ.pi S
  let W:ℕ:=∑ i,w i
  have hW:0<W:=lt_of_lt_of_le hw (Finset.single_le_sum (fun i _=>Nat.zero_le _) (Finset.mem_univ 0))
  have hs:MeasurableSet s:=MeasurableSet.univ_pi hS
  have hp:∀x∈s,0<x 0:=by
    intro x hx
    have h:=(Set.mem_univ_pi.mp hx) 0
    rw [hz] at h
    exact h.1
  rw [weightedChart_lintegral w σ hσ hw hs hp]
  have he:∀ᵐ x ∂volume.restrict s,
      ENNReal.ofReal ((w 0:ℝ)*x 0^(W-1))*
        (ENNReal.ofReal ((anchorRadius w (weightedChart w σ x))^m)*
          f (normalizedTail w (weightedChart w σ x))) =
      ENNReal.ofReal ((w 0:ℝ)*x 0^(W-1+m))*f (fun i=>x i.succ) := by
    filter_upwards [self_mem_ae_restrict hs] with x hx
    rw [normalizedTail_chart w σ hσ hw x (hp x hx),anchorRadius_chart w σ hσ hw x (hp x hx),
      ←mul_assoc,←ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hp x hx).le _)),pow_add]
    simp only [mul_assoc]
  rw [lintegral_congr_ae he]
  let mu:Fin (n+1)→Measure ℝ:=fun i=>volume.restrict (S i)
  have hm:volume.restrict s=Measure.pi mu:=by
    change (Measure.pi fun _ : Fin (n+1)=>(volume:Measure ℝ)).restrict (univ.pi S)=_
    exact Measure.restrict_pi_pi (fun _ : Fin (n+1)=>(volume:Measure ℝ)) S
  rw [hm]
  let g:=fun t:ℝ=>ENNReal.ofReal ((w 0:ℝ)*t^(W-1+m))
  have hg:Measurable g:=by unfold g;fun_prop
  have hmp:=measurePreserving_piFinSuccAbove mu 0
  have hprod:Measurable (fun p:ℝ×(Fin n→ℝ)=>g p.1*f p.2) :=
    (hg.comp measurable_fst).mul (hf.comp measurable_snd)
  change (∫⁻ x,g (x 0)*f (fun i=>x i.succ) ∂Measure.pi mu)=_
  calc
    _ = ∫⁻ p:ℝ×(Fin n→ℝ),g p.1*f p.2 ∂((mu 0).prod (Measure.pi fun i=>mu i.succ)) := by
      change (∫⁻ x,g (x 0)*f (Fin.tail x) ∂Measure.pi mu) = _
      simpa [Fin.zero_succAbove,Function.comp_def] using hmp.lintegral_comp hprod
    _ = (∫⁻ t,g t ∂mu 0)*(∫⁻ z,f z ∂Measure.pi (fun i=>mu i.succ)) := by
      exact lintegral_prod_mul hg.aemeasurable hf.aemeasurable
    _ = _ := by
      congr 1
      have hi:IntervalIntegrable (fun t:ℝ=>(w 0:ℝ)*t^(W-1+m)) volume 0 a :=
        (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
      change (∫⁻ t,ENNReal.ofReal ((w 0:ℝ)*t^(W-1+m)) ∂volume.restrict (S 0))=_
      rw [hz,←ofReal_integral_eq_lintegral_ofReal hi.1]
      · rw [←intervalIntegral.integral_of_le ha,intervalIntegral.integral_const_mul,integral_pow]
        have hw':W-1+m+1=W+m:=by omega
        rw [hw',zero_pow (by omega : W+m≠0),sub_zero]
        congr 1
        have hc:((W-1+m:ℕ):ℝ)+1=((W+m:ℕ):ℝ):=by exact_mod_cast hw'
        rw [hc, ←mul_div_assoc]
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
        exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _)

#print axioms normalizedTail_chart
#print axioms weightedChart_direction_moment
end
end ChapterSixVolume
