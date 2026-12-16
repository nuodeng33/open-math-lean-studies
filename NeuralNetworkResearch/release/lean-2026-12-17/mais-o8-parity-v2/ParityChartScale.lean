import ParityGaussianFinal
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.WithDensity
/-! # Exact positive chart volume factor, via finite-dimensional Haar scaling -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
open MAIS.CoinLine.Parity

abbrev Plane := ℝ × ℝ
abbrev Hidden3 := ℝ × Plane
abbrev Box := ℝ × Hidden3
def scale (c h : ℝ) (p : Box) : Box :=
  (p.1,c*p.2.1,(h*p.1) • p.2.2)
def unscale (c h : ℝ) (p : Box) : Box :=
  (p.1,c⁻¹*p.2.1,(h*p.1)⁻¹ • p.2.2)
def positive : Set Box := {p | 0 < p.1}
def jac (c h r : ℝ) := c*h^2*r^2


theorem scale_m (c h : ℝ) : Measurable (scale c h) := by unfold scale;fun_prop
theorem unscale_m (c h : ℝ) : Measurable (unscale c h) := by unfold unscale;fun_prop

theorem scale_inv {c h : ℝ} (hc : 0 < c) (hh : 0 < h) {p : Box} (hp : p ∈ positive) :
    scale c h (unscale c h p) = p := by
  have hr : 0 < p.1 := hp
  unfold scale unscale
  simp only [←mul_assoc, mul_inv_cancel₀ hc.ne',one_mul,smul_smul,mul_inv_cancel₀ (mul_pos hh hr).ne',one_smul]
theorem inv_scale {c h : ℝ} (hc : 0 < c) (hh : 0 < h) {p : Box} (hp : p ∈ positive) :
    unscale c h (scale c h p) = p := by
  have hr : 0 < p.1 := hp
  unfold scale unscale
  simp only [←mul_assoc, inv_mul_cancel₀ hc.ne',one_mul,smul_smul,inv_mul_cancel₀ (mul_pos hh hr).ne',one_smul]

theorem scale_event {c h : ℝ} (hc : 0 < c) (hh : 0 < h) {E : Set Box} (hE : E ⊆ positive) :
    scale c h '' E = positive ∩ unscale c h ⁻¹' E := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨show 0 < x.1 from hE hx, by change unscale c h (scale c h x) ∈ E; rw [inv_scale hc hh (hE hx)]; exact hx⟩
  · rintro ⟨hp,he⟩
    exact ⟨unscale c h p,he,scale_inv hc hh hp⟩

theorem scale_event_m {c h : ℝ} (hc : 0 < c) (hh : 0 < h) {E : Set Box}
    (hE : E ⊆ positive) (hEm : MeasurableSet E) : MeasurableSet (scale c h '' E) := by
  rw [scale_event hc hh hE]
  exact (measurableSet_lt measurable_const measurable_fst).inter (hEm.preimage (unscale_m c h))

theorem scale_fiber {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    {f : Hidden3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z : Hidden3, f (c*z.1,t • z.2)) =
      ENNReal.ofReal ((c*t^2)⁻¹)*(∫⁻ z : Hidden3, f z) := by
  let S : ℝ → ℝ := fun x => c*x
  let P : Plane → Plane := fun x => t • x
  have hS : Measurable S := by unfold S;fun_prop
  have hP : Measurable P := by unfold P;fun_prop
  have hmapS : Measure.map S volume = ENNReal.ofReal c⁻¹ • (volume : Measure ℝ) := by
    have hh := Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne'
    simpa only [S,smul_eq_mul,Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr hc)] using hh
  have hmapP : Measure.map P volume = ENNReal.ofReal (t^2)⁻¹ • (volume : Measure Plane) := by
    have hh := Measure.map_addHaar_smul (volume : Measure Plane) ht.ne'
    have hdim : Module.finrank ℝ Plane = 2 := by unfold Plane;rw [Module.finrank_prod,Module.finrank_self] 
    simpa only [P,hdim,abs_of_pos (inv_pos.mpr (pow_pos ht 2))] using hh
  change (∫⁻ z, f (Prod.map S P z) ∂((volume : Measure ℝ).prod (volume : Measure Plane))) = _
  rw [←lintegral_map hf (hS.prodMap hP),←Measure.map_prod_map _ _ hS hP,hmapS,hmapP,
    Measure.prod_smul_left,Measure.prod_smul_right,lintegral_smul_measure,lintegral_smul_measure]
  simp only [smul_eq_mul,←mul_assoc,←ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),mul_inv]
  rfl

theorem radial_jacobian {c h : ℝ} (hc : 0 < c) (hh : 0 < h) {E : Set Box}
    (hE : E ⊆ positive) (hEm : MeasurableSet E) {G : Box → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ x in scale c h '' E, G x) =
      ∫⁻ x in E, ENNReal.ofReal (jac c h x.1)*G (scale c h x) := by
  let U := scale c h '' E
  let H := U.indicator G
  have hU := scale_event_m hc hh hE hEm
  have hH : Measurable H := hG.indicator hU
  have hGm : Measurable (fun x : Box => ENNReal.ofReal (jac c h x.1)*G (scale c h x)) := by
    have hj : Measurable (fun x : Box => jac c h x.1) := by unfold jac;fun_prop
    exact (ENNReal.measurable_ofReal.comp hj).mul (hG.comp (scale_m c h))
  rw [←lintegral_indicator hU,←lintegral_indicator hEm]
  change (∫⁻ x, H x) = ∫⁻ x, E.indicator (fun x : Box => ENNReal.ofReal (jac c h x.1)*G (scale c h x)) x
  change (∫⁻ x, H x ∂((volume : Measure ℝ).prod (volume : Measure Hidden3))) =
    ∫⁻ x, E.indicator (fun x : Box => ENNReal.ofReal (jac c h x.1)*G (scale c h x)) x ∂((volume : Measure ℝ).prod (volume : Measure Hidden3))
  rw [lintegral_prod _ hH.aemeasurable,lintegral_prod _ (hGm.indicator hEm).aemeasurable]
  apply lintegral_congr
  intro r
  let j := ENNReal.ofReal (jac c h r)
  by_cases hr : 0 < r
  · have hHr : Measurable (fun z : Hidden3 => H (r,z)) := hH.comp (measurable_const.prodMk measurable_id)
    have hl := scale_fiber hc (mul_pos hh hr) hHr
    have he (z : Hidden3) :
        E.indicator (fun x : Box => ENNReal.ofReal (jac c h x.1)*G (scale c h x)) (r,z) =
        j*H (scale c h (r,z)) := by
      have hi : scale c h (r,z) ∈ U ↔ (r,z) ∈ E := by
        unfold U
        rw [scale_event hc hh hE]
        change 0 < r ∧ unscale c h (scale c h (r,z)) ∈ E ↔ _
        rw [inv_scale hc hh (show (r,z) ∈ positive from hr)]
        exact and_iff_right hr
      by_cases h : (r,z) ∈ E
      · unfold H
        rw [Set.indicator_of_mem h,Set.indicator_of_mem (hi.mpr h)]
      · unfold H
        rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt hi.mp h),mul_zero]
    simp only [he]
    have hcomp : Measurable (fun z : Hidden3 => H (scale c h (r,z))) :=
      (hH.comp (scale_m c h)).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul j hcomp]
    change _ = j * ∫⁻ z : Hidden3, H (r,c*z.1,(h*r) • z.2)
    rw [hl,←mul_assoc]
    have hx : 0 < jac c h r := by unfold jac;positivity
    have hy : c*(h*r)^2 = jac c h r := by unfold jac;ring
    rw [hy,show j*ENNReal.ofReal (jac c h r)⁻¹=1 by
      unfold j
      rw [←ENNReal.ofReal_mul hx.le,mul_inv_cancel₀ hx.ne',ENNReal.ofReal_one],one_mul]
  · have hi (z : Hidden3) : H (r,z) = 0 := by
      unfold H U
      apply Set.indicator_of_notMem
      rintro ⟨p,hp,he⟩
      have hx : p.1 = r := congrArg Prod.fst he
      exact hr (hx ▸ (show 0 < p.1 from hE hp))
    have hk (z : Hidden3) : (r,z) ∉ E := fun hz => hr (hE hz)
    simp only [hi,lintegral_zero,Set.indicator_of_notMem (hk _)]

#print axioms radial_jacobian


end MAIS.CoinLine.ParityChart
