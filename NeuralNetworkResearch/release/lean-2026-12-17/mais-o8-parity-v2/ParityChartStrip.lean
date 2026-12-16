import ParityChartScale
/-! # §C last-doubt strip volumes are uniform in the affine guard offset. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal

def strip (a b c w R : ℝ) : Set Plane :=
  {x | x.2 ∈ Icc (-R) R ∧ |a*x.1+b*x.2+c| ≤ w}

theorem strip_m (a b c w R : ℝ) : MeasurableSet (strip a b c w R) := by
  exact (measurable_snd measurableSet_Icc).inter
    (measurableSet_le (by fun_prop : Measurable (fun x : Plane => |a*x.1+b*x.2+c|)) measurable_const)

theorem strip_slice {a c w : ℝ} (ha : a ≠ 0) (hw : 0 ≤ w) :
    volume {x : ℝ | |a*x+c| ≤ w} = ENNReal.ofReal (2*w/|a|) := by
  let f : ℝ → ℝ := fun x => a*x
  have hm : Measurable f := by unfold f;fun_prop
  have hr : {x : ℝ | |a*x+c| ≤ w} = f ⁻¹' Icc (-w-c) (w-c) := by
    ext x
    change |a*x+c| ≤ w ↔ -w-c ≤ a*x ∧ a*x ≤ w-c
    rw [abs_le]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  rw [hr,←Measure.map_apply hm measurableSet_Icc]
  have hmap : Measure.map f volume = ENNReal.ofReal |a⁻¹| • (volume : Measure ℝ) := by
    simpa only [f,smul_eq_mul, Module.finrank_self,pow_one] using
      Measure.map_addHaar_smul (volume : Measure ℝ) ha
  rw [hmap,Measure.smul_apply,Real.volume_Icc,smul_eq_mul,
    show w-c-(-w-c) = 2*w by ring,abs_inv,
    ←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem strip_volume {a b c w R : ℝ} (ha : a ≠ 0) (hw : 0 ≤ w) :
    (volume : Measure Plane) (strip a b c w R) =
      ENNReal.ofReal (2*R)*ENNReal.ofReal (2*w/|a|) := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ)) (strip a b c w R) = _
  rw [Measure.prod_apply_symm (strip_m ..)]
  have h (y : ℝ) : volume ((fun x : ℝ => (x,y)) ⁻¹' strip a b c w R) =
      (Icc (-R) R).indicator (fun _ => ENNReal.ofReal (2*w/|a|)) y := by
    by_cases hy : y ∈ Icc (-R) R
    · rw [Set.indicator_of_mem hy]
      rw [show (fun x : ℝ => (x,y)) ⁻¹' strip a b c w R =
          {x : ℝ | |a*x+(b*y+c)| ≤ w} by
        ext x;change y ∈ Icc (-R) R ∧ |a*x+b*y+c| ≤ w ↔ _;simp [hy,add_assoc]]
      exact strip_slice ha hw
    · rw [indicator_of_notMem hy]
      rw [show (fun x : ℝ => (x,y)) ⁻¹' strip a b c w R = ∅ by
        ext x;change y ∈ Icc (-R) R ∧ |a*x+b*y+c| ≤ w ↔ False;simp [hy]]
      exact measure_empty
  simp only [h,lintegral_indicator measurableSet_Icc,setLIntegral_const,Real.volume_Icc,
    show R - -R = 2*R by ring,mul_comm]

theorem bounded_strip_volume {a b c w R : ℝ} (ha : a ≠ 0) (hw : 0 ≤ w)
    {X : Set Plane} (hX : X ⊆ strip a b c w R) :
    (volume : Measure Plane) X ≤ ENNReal.ofReal (2*R)*ENNReal.ofReal (2*w/|a|) :=
  (measure_mono hX).trans_eq (strip_volume ha hw)

#print axioms bounded_strip_volume


end MAIS.CoinLine.ParityChart
