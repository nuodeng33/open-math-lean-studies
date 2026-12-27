module

public import TR03.GaussLaw
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Real Gaussian moment generating function bounds for squared coordinates. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Gauss
open Real MeasureTheory ProbabilityTheory
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

private theorem exp_sq (a b : ℝ) (ha : 0 < 1 - 2*a)
    (hb : 1 ≤ Real.exp (2*b) * (1 - 2*a)) :
    Integrable (fun x : ℝ => Real.exp (a*x^2)) (gaussianReal 0 1) ∧
    (∫ x : ℝ, Real.exp (a*x^2) ∂gaussianReal 0 1) ≤ Real.exp b := by
  have hc : 0 < 1/2 - a := by linarith
  have hp : 0 < π := Real.pi_pos
  have ht : (∫ x : ℝ, Real.exp (a*x^2) ∂gaussianReal 0 1)
      = (√(2 * π))⁻¹ * √(π / (1/2-a)) := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
    have he (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (a*x^2) =
        (√(2 * π))⁻¹ * Real.exp (-(1/2-a)*x^2) := by
      simp only [gaussianPDFReal,sub_zero,NNReal.coe_one,mul_one,smul_eq_mul,
        mul_assoc,← Real.exp_add]
      congr 2
      ring
    simp_rw [he]
    rw [integral_const_mul,integral_gaussian]
  have hs : (∫ x : ℝ, Real.exp (a*x^2) ∂gaussianReal 0 1)^2 * (1-2*a) = 1 := by
    rw [ht,mul_pow,inv_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
  constructor
  · by_contra hi
    rw [integral_undef hi] at hs
    simp at hs
  · rw [two_mul,Real.exp_add,← pow_two] at hb
    have hmul := le_of_mul_le_mul_right (hs.le.trans hb) ha
    nlinarith [Real.exp_pos b]

private theorem exp_sq_upper (w : ℝ) (hw : 0 ≤ w) (hl : w ≤ 1) :
    Integrable (fun x : ℝ => Real.exp (w/4*x^2)) (gaussianReal 0 1) ∧
    (∫ x : ℝ, Real.exp (w/4*x^2) ∂gaussianReal 0 1) ≤ Real.exp (w/2) := by
  apply exp_sq (w/4) (w/2) (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith : 0 ≤ 1 - 2*(w/4)))
  nlinarith

private theorem exp_sq_lower (w : ℝ) (hw : 0 ≤ w) (hl : w ≤ 1) :
    Integrable (fun x : ℝ => Real.exp (-w/2*x^2)) (gaussianReal 0 1) ∧
    (∫ x : ℝ, Real.exp (-w/2*x^2) ∂gaussianReal 0 1) ≤ Real.exp (-w/4) := by
  apply exp_sq (-w/2) (-w/4) (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith : 0 ≤ 1 - 2*(-w/2)))
  nlinarith


private theorem weighted_tail (a b : ι → ℝ) (z : ℝ)
    (h : ∀ i, Integrable (fun x : ℝ => Real.exp (a i*x^2)) (gaussianReal 0 1) ∧
      (∫ x : ℝ, Real.exp (a i*x^2) ∂gaussianReal 0 1) ≤ Real.exp (b i)) :
    (iid ι).real {x | z ≤ ∑ i, a i * (x i)^2} ≤ Real.exp ((∑ i, b i) - z) := by
  let f (i : ι) (t : ℝ) := Real.exp (a i*t^2)
  have hi : Integrable (fun x : ι → ℝ => ∏ i, f i (x i)) (iid ι) :=
    Integrable.fintype_prod (f := f) (fun i => (h i).1)
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le) hi (Real.exp z)
  have he : {x : ι → ℝ | Real.exp z ≤ ∏ i, f i (x i)}
      = {x | z ≤ ∑ i, a i * (x i)^2} := by
    ext x
    simp only [Set.mem_ofPred_eq,f,← Real.exp_sum, Real.exp_le_exp]
  rw [he] at hm
  apply le_of_mul_le_mul_left _ (Real.exp_pos z)
  refine hm.trans ?_
  rw [← Real.exp_add,add_sub_cancel,Real.exp_sum]
  unfold iid
  refine (integral_fintype_prod_eq_prod f (μ := fun _ => gaussianReal 0 1)).le.trans ?_
  exact Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    (fun i _ => (h i).2)

theorem iid_upper (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1)
    {M : ℝ} (hM : 16 * (∑ i, w i) ≤ M) :
    (iid ι).real {x | M ≤ ∑ i, w i * (x i)^2} ≤ Real.exp (-M/8) := by
  have hh := weighted_tail (fun i => w i/4) (fun i => w i/2) (M/4)
    (fun i => exp_sq_upper (w i) (hw i) (hw' i))
  refine le_trans (measureReal_mono ?_) (hh.trans (Real.exp_le_exp.mpr ?_))
  · intro x hx
    simp only [Set.mem_ofPred_eq,div_mul_eq_mul_div,← Finset.sum_div] at hx ⊢
    linarith
  · rw [← Finset.sum_div]
    have : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
    linarith

theorem iid_lower (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) :
    (iid ι).real {x | (∑ i, w i * (x i)^2) ≤ (∑ i, w i)/4}
      ≤ Real.exp (-(∑ i, w i)/8) := by
  have hh := weighted_tail (fun i => -w i/2) (fun i => -w i/4) (-(∑ i, w i)/8)
    (fun i => exp_sq_lower (w i) (hw i) (hw' i))
  refine le_trans (measureReal_mono ?_) (hh.trans (Real.exp_le_exp.mpr ?_))
  · intro x hx
    simp only [Set.mem_ofPred_eq,div_mul_eq_mul_div,neg_mul,← Finset.sum_div,
      Finset.sum_neg_distrib] at hx ⊢
    linarith
  · rw [← Finset.sum_div,Finset.sum_neg_distrib]
    linarith


theorem upper (w : ι → κ → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hw' : ∀ i j, w i j ≤ 1)
    {M : ℝ} (hM : 16 * (∑ i, ∑ j, w i j) ≤ M) :
    (law ι κ).real {G | M ≤ ∑ i, ∑ j, w i j * (G i j) ^ 2} ≤ Real.exp (-M / 8) := by
  have hm : MeasurableSet {G : Matrix ι κ ℝ | M ≤ ∑ i, ∑ j, w i j * (G i j)^2} :=
    isClosed_le continuous_const (by fun_prop) |>.measurableSet
  rw [← pack_preserving.measureReal_preimage hm.nullMeasurableSet]
  have hs := iid_upper (fun t : ι × κ => w t.1 t.2)
    (fun t => hw _ _) (fun t => hw' _ _) (M := M) (by rwa [Fintype.sum_prod_type])
  simp only [Fintype.sum_prod_type] at hs
  exact hs

theorem lower (w : ι → κ → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hw' : ∀ i j, w i j ≤ 1) :
    (law ι κ).real {G | (∑ i, ∑ j, w i j * (G i j) ^ 2) ≤ (∑ i, ∑ j, w i j) / 4}
      ≤ Real.exp (-(∑ i, ∑ j, w i j) / 8) := by
  have hm : MeasurableSet {G : Matrix ι κ ℝ |
      (∑ i, ∑ j, w i j * (G i j)^2) ≤ (∑ i, ∑ j, w i j) / 4} :=
    isClosed_le (by fun_prop) continuous_const |>.measurableSet
  rw [← pack_preserving.measureReal_preimage hm.nullMeasurableSet]
  have hs := iid_lower (fun t : ι × κ => w t.1 t.2) (fun t => hw _ _) (fun t => hw' _ _)
  simp only [Fintype.sum_prod_type] at hs
  exact hs

end TR03.Gauss
