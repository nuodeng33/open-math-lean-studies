module
public import PlaneRatio
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
@[expose] public section

/-! Explicit Gram frame. We work on ordinary product coordinates and
normalize the change-of-Haar constant on the Gaussian probability law. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {v : ℝ≥0}
attribute [local instance] hiddenHaar

theorem p3_radial (v : ℝ≥0) (u : Hidden) :
    p3 v u = (√(2 * π * v))⁻¹ ^ 3 * exp (-(norm₂ u ^2)/(2*v)) := by
  simp only [p3,gaussianPDFReal,sub_zero,norm2_sq,neg_add,add_div,exp_add]
  ring

theorem rotation_law (hv : v ≠ 0) {T : Hidden →ₗ[ℝ] Hidden}
    (h : ∀ u, norm₂ (T u) ^ 2 = norm₂ u ^ 2) {F : Set Hidden} (hm : MeasurableSet F) :
    (hiddenLaw v).real (T ⁻¹' F) = (hiddenLaw v).real F := by
  have hk : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    by_contra hn
    have hz := h u
    rw [hu] at hz
    have hh : norm₂ (0:Hidden)^2 = 0 := by simp [norm2_sq]
    exact (pow_pos (norm2_pos hn) 2).ne' (hz.symm.trans hh)
  have hd : (LinearMap.det T) ≠ 0 := fun he => LinearMap.det_eq_zero_iff_ker_ne_bot.mp he hk
  have ht := T.continuous_of_finiteDimensional.measurable
  have aux (J : Set Hidden) (hj : MeasurableSet J) :
      (hiddenLaw v).real (T ⁻¹' J) = |(LinearMap.det T)⁻¹| * (hiddenLaw v).real J := by
    rw [mass3 hv (hj.preimage ht),mass3 hv hj]
    have he : (T ⁻¹' J).indicator (p3 v) =
        fun u => J.indicator (p3 v) (T u) := by
      funext u
      by_cases hu : T u ∈ J
      · rw [indicator_of_mem (show u ∈ T ⁻¹' J from hu),indicator_of_mem hu,
          p3_radial, p3_radial,h u]
      · rw [indicator_of_notMem (show u ∉ T ⁻¹' J from hu),indicator_of_notMem hu]
    rw [he,← integral_map ht.aemeasurable ((p3_m v).indicator hj).aestronglyMeasurable,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd,integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul]
  have h0 := aux univ MeasurableSet.univ
  rw [preimage_univ,probReal_univ,mul_one] at h0
  rw [aux F hm,←h0,one_mul]

def Δ (x y : Point) := ip x x * ip y y - ip x y ^ 2

def perp (x y : Point) (u : Hidden) :=
  (x.1 * y.2 - x.2 * y.1) * u.1 + (x.2 - y.2)*u.2.1 + (y.1 - x.1)*u.2.2

def frame (x y : Point) : Hidden →ₗ[ℝ] Hidden where
  toFun u := (perp x y u / √(Δ x y), gate u x / √(ip x x),
    (ip x x * gate u y - ip x y * gate u x) / (√(Δ x y) * √(ip x x)))
  map_add' a b := by
    ext <;> simp [perp,gate] <;> ring
  map_smul' a b := by
    ext <;> simp [perp,gate] <;> ring

theorem frame_norm {x y : Point} (hd : 0 < Δ x y) (u : Hidden) :
    norm₂ (frame x y u) ^ 2 = norm₂ u ^ 2 := by
  have ha : 0 < ip x x := by unfold ip; nlinarith [sq_nonneg x.1,sq_nonneg x.2]
  simp only [norm2_sq,frame,LinearMap.coe_mk,AddHom.coe_mk,div_pow,mul_pow,
    Real.sq_sqrt ha.le,Real.sq_sqrt hd.le]
  field_simp
  unfold Δ ip perp gate
  ring

#print axioms rotation_law
#print axioms frame_norm
end MAIS.CoinLine.Mixed.Geometry
