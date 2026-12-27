import SevenChangeVariables
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
open MeasureTheory Set
open scoped ENNReal BigOperators Interval
namespace ChapterSixVolume
noncomputable section

/-- Exact radial chart mass for arbitrary measurable product ranges of
the remaining coordinates. This proves the factorization that yields
independent normalized coordinates and anchor weights, with actual
weighted chart not just a proposed density. -/
theorem weightedChart_volume_product {n : ℕ} (w : Fin (n+1)→ℕ) (σ a : ℝ)
    (hσ : |σ|=1) (hw : 0<w 0) (ha : 0≤a)
    (S : Fin (n+1)→Set ℝ) (hS : ∀ i, MeasurableSet (S i))
    (hzero : S 0=Ioc 0 a) :
    volume (weightedChart w σ '' (univ.pi S)) =
      ENNReal.ofReal ((w 0:ℝ)*a^((∑ i,w i))/(∑ i,w i:ℕ))*
        ∏ i : Fin n, volume (S i.succ) := by
  let s := univ.pi S
  let W : ℕ := ∑ i,w i
  have hW : 0<W := lt_of_lt_of_le hw (Finset.single_le_sum (fun i _=>Nat.zero_le _) (Finset.mem_univ 0))
  have hsm : MeasurableSet s := MeasurableSet.univ_pi hS
  have hpos : ∀ x∈s, 0<x 0 := by
    intro x hx
    have hz := (Set.mem_univ_pi.mp hx) 0
    rw [hzero] at hz
    exact hz.1
  have he := weightedChart_lintegral w σ hσ hw hsm hpos (fun _=>1)
  simp only [mul_one,one_mul,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter] at he
  change volume (weightedChart w σ '' s)=_
  rw [he]
  let mu : Fin (n+1)→Measure ℝ := fun i=>volume.restrict (S i)
  have hm : volume.restrict s=Measure.pi mu := by
    change (Measure.pi fun _ : Fin (n+1) => (volume:Measure ℝ)).restrict (univ.pi S)=_
    exact Measure.restrict_pi_pi (fun _ : Fin (n+1) => (volume : Measure ℝ)) S
  rw [hm]
  let f := fun t:ℝ => ENNReal.ofReal ((w 0:ℝ)*t^(W-1))
  let eqv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0
  have hp := measurePreserving_piFinSuccAbove mu 0
  have hf : Measurable f := by unfold f; fun_prop
  change (∫⁻ x, f (x 0) ∂Measure.pi mu)=_
  calc
    _ = ∫⁻ y : ℝ×(Fin n→ℝ), f y.1 ∂((mu 0).prod (Measure.pi fun i=>mu i.succ)) := by
      have hfv : Measurable (fun y:ℝ×(Fin n→ℝ)=>f y.1) := hf.comp measurable_fst
      simpa [eqv,Fin.zero_succAbove,Function.comp_def] using hp.lintegral_comp hfv
    _ = (∫⁻ t, f t ∂mu 0)*∏ i:Fin n, volume (S i.succ) := by
      have hmr : ∫⁻ t:(Fin n→ℝ), (1:ℝ≥0∞) ∂Measure.pi (fun i=>mu i.succ) =
        ∏ i:Fin n, volume (S i.succ) := by
        rw [lintegral_const,one_mul,←Set.pi_univ,Measure.pi_pi]
        simp [mu]
      rw [←hmr,←lintegral_prod_mul hf.aemeasurable measurable_const.aemeasurable]
      simp
    _ = _ := by
      congr 1
      have hI : IntervalIntegrable (fun t:ℝ=>(w 0:ℝ)*t^(W-1)) volume 0 a :=
        (continuous_const.mul (continuous_pow (W-1))).intervalIntegrable _ _
      change (∫⁻ t, ENNReal.ofReal ((w 0:ℝ)*t^(W-1)) ∂volume.restrict (S 0))=_
      rw [hzero,←ofReal_integral_eq_lintegral_ofReal hI.1]
      · rw [←intervalIntegral.integral_of_le ha,intervalIntegral.integral_const_mul,integral_pow]
        have hW' : W-1+1=W := by omega
        rw [hW',zero_pow hW.ne',sub_zero]
        push_cast
        have hreal : (↑(W-1):ℝ)+1=(W:ℝ) := by
          exact_mod_cast hW'
        rw [hreal]
        have hsum : (W:ℝ)=∑ i,(w i:ℝ) := by
          unfold W
          exact Nat.cast_sum _ _
        rw [hsum]
        simp only [mul_div_assoc, W]
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
        exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht.1.le _)

#print axioms weightedChart_volume_product
end
end ChapterSixVolume
