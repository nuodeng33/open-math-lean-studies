module
public import SliceDensity
public import BaselineBound
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
@[expose] public section

/-! Analytic ratio density and the exact baseline ratio tail. -/
open Filter MeasureTheory Real Set
open scoped Topology
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

def radial (z : ℝ) := ((1 + z^2)^2)⁻¹
def prim (z : ℝ) := (arctan z + z/(1+z^2))/2

@[fun_prop] theorem radial_cts : Continuous radial := by
  unfold radial
  fun_prop (disch := intros; positivity)

theorem radial_nn (z : ℝ) : 0 ≤ radial z := by unfold radial; positivity

theorem radial_int : Integrable radial := by
  apply integrable_inv_one_add_sq.mono' radial_cts.aestronglyMeasurable
  apply ae_of_all
  intro z
  rw [Real.norm_of_nonneg (radial_nn _)]
  exact inv_anti₀ (by positivity) (le_self_pow₀ (by linarith [sq_nonneg z]) (by decide : 2 ≠ 0))

theorem prim_deriv (z : ℝ) : HasDerivAt prim (radial z) z := by
  have hz : 1+z^2 ≠ 0 := by positivity
  have h := ((hasDerivAt_arctan z).add
    ((hasDerivAt_id' z).div (((hasDerivAt_id' z).pow 2).const_add 1) hz)).div_const 2
  convert h using 1
  · funext x
    rfl
  · simp only [Pi.pow_apply, radial]
    field_simp
    ring

theorem prim_top : Tendsto prim atTop (𝓝 (π/4)) := by
  have hs : Tendsto (fun z : ℝ => z + z⁻¹) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    exact le_add_of_nonneg_right (by positivity)
  have ht : Tendsto (fun z : ℝ => z/(1+z^2)) atTop (𝓝 0) := by
    refine hs.inv_tendsto_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    change (z+z⁻¹)⁻¹ = z/(1+z^2)
    field_simp
    ring
  have h := ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).add ht).div_const 2
  rw [add_zero,show π/2/2 = π/4 by ring] at h
  exact h

theorem prim_bot : Tendsto prim atBot (𝓝 (-(π/4))) := by
  have h : Tendsto (fun z : ℝ => prim (-z)) atBot (𝓝 (π/4)) :=
    prim_top.comp tendsto_neg_atBot_atTop
  refine h.neg.congr fun z => ?_
  simp [prim,arctan_neg]
  ring

theorem radial_total : (∫ z, radial z) = π/2 := by
  rw [integral_of_hasDerivAt_of_tendsto prim_deriv radial_int prim_bot prim_top]
  ring

def dominantRatios : Set ℝ := {z | 1 ≤ (31/32:ℝ)*z^2}

theorem dominant_m : MeasurableSet dominantRatios :=
  measurableSet_le measurable_const (by fun_prop)

theorem radial_dominant : 2/π * (∫ z in dominantRatios, radial z) = AngleCert.e := by
  let s : ℝ := √(31/32)
  have hs : 0 < s := by unfold s; positivity
  have he : s^2 = 31/32 := Real.sq_sqrt (by norm_num)
  have heq : dominantRatios = Iic (-(s⁻¹)) ∪ Ici (s⁻¹) := by
    ext z
    change 1 ≤ (31/32:ℝ)*z^2 ↔ z ≤ -(s⁻¹) ∨ s⁻¹ ≤ z
    rw [← he, ← mul_pow, ← one_pow 2 (M:=ℝ), sq_le_sq, abs_one,abs_mul,abs_of_pos hs,
        ← div_le_iff₀' hs,one_div,le_abs]
    grind
  have hdis : Disjoint (Iic (-(s⁻¹))) (Ici (s⁻¹)) :=
    disjoint_left.mpr fun z hz hz' =>
      (neg_lt_self (inv_pos.mpr hs)).not_ge (le_trans hz' hz)
  have hh : s⁻¹/(1+(s⁻¹)^2) = s / (63/32) := by
    rw [show (63:ℝ)/32 = 1+s^2 by rw [he];norm_num]
    field_simp
    ring
  rw [heq,setIntegral_union hdis measurableSet_Ici radial_int.integrableOn radial_int.integrableOn,
    integral_Ici_eq_integral_Ioi,
    integral_Iic_of_hasDerivAt_of_tendsto' (fun z _ => prim_deriv z) radial_int.integrableOn prim_bot,
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ => prim_deriv z) radial_int.integrableOn prim_top]
  unfold prim
  rw [arctan_neg,neg_sq,neg_div,hh,arctan_inv_of_pos hs]
  change _ = 2*(arctan s - s/(63/32)) / π
  ring

#print axioms radial_total
#print axioms radial_dominant
end MAIS.CoinLine.Mixed.Geometry
