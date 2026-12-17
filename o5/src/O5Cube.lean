module

public import O5LimitSupport
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! Independent Gaussian mass of a Euclidean-centered coordinate cube.
This is the density lower bound used in O5 §3, without replacing the
independent Gaussian coordinates by an ambient norm proxy. -/
open Real Set MeasureTheory ProbabilityTheory MAIS.SelectionGaussianSupport
open scoped ENNReal NNReal
namespace MAIS.SelectionGaussianQuantitative
noncomputable section

def densityLower (τ : ℝ≥0) (v h : ℝ) :=
  (sqrt (2*π*(τ:ℝ)^2))⁻¹ * exp (-(|v|+h)^2 / (2*(τ:ℝ)^2))

theorem interval_mass {τ : ℝ≥0} (hτ : 0 < τ) (v : ℝ) {h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal (2*h*densityLower τ v h) ≤ gaussianReal 0 (τ^2) (Ioo (v-h) (v+h)) := by
  rw [gaussianReal_apply_eq_integral 0 (pow_ne_zero 2 hτ.ne')]
  let U := Ioo (v-h) (v+h)
  have hvol : volume.real U = 2*h := by
    rw [measureReal_def, volume_Ioo, ENNReal.toReal_ofReal]
    · ring
    · linarith
  have hg : 0 < 2*(τ:ℝ)^2 := by positivity
  have hbound (x : ℝ) (hx : x ∈ U) : densityLower τ v h ≤ gaussianPDFReal 0 (τ^2) x := by
    have hδ : |x-v| ≤ h := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hq : |x| ≤ |v|+h := by
      calc
        _ = |(x-v)+v| := by rw [sub_add_cancel]
        _ ≤ |x-v|+|v| := abs_add_le _ _
        _ ≤ _ := by linarith
    unfold densityLower gaussianPDFReal
    simp only [NNReal.coe_pow, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hg.le
    rw [← sq_abs x]
    exact neg_le_neg (pow_le_pow_left₀ (abs_nonneg _) hq 2)
  have hl := setIntegral_mono_on
    (integrableOn_const (C:=densityLower τ v h) (s:=U) (μ:=volume)
      (by exact measure_Ioo_lt_top.ne))
    (integrable_gaussianPDFReal 0 (τ^2)).restrict measurableSet_Ioo hbound
  rw [setIntegral_const,smul_eq_mul,hvol] at hl
  exact ENNReal.ofReal_le_ofReal hl

variable {Q : Type*} [Fintype Q]

def cube (v : Q → ℝ) (h : ℝ) : Set (Q → ℝ) := univ.pi fun j => Ioo (v j-h) (v j+h)

def cubeMassLower (Q : Type*) [Fintype Q] (τ : ℝ≥0) (r h : ℝ) :=
  ((2*h) * (sqrt (2*π*(τ:ℝ)^2))⁻¹)^(Fintype.card Q) *
    exp (-(r+sqrt (Fintype.card Q)*h)^2/(2*(τ:ℝ)^2))

theorem cube_mass {τ : ℝ≥0} (hτ : 0 < τ) (v : Q → ℝ) {r h : ℝ} (hr : 0 ≤ r)
    (hh : 0 < h) (hv : ∑ j, (v j)^2 ≤ r^2) :
    0 < cubeMassLower Q τ r h ∧
      ENNReal.ofReal (cubeMassLower Q τ r h) ≤ iidGaussian Q τ (cube v h) := by
  have hn : 0 ≤ (Fintype.card Q : ℝ) := by positivity
  have hg : 0 < 2*(τ:ℝ)^2 := by positivity
  refine ⟨by unfold cubeMassLower; positivity,?_⟩
  have h1 : ∑ j, |v j| ≤ r * sqrt (Fintype.card Q) := by
    have H := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => |v j|) (fun _ => (1:ℝ))
    simp only [mul_one,sq_abs,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
    have hR : sqrt (∑ j, (v j)^2) ≤ r := (sqrt_le_left hr).mpr hv
    exact H.trans (by simpa using mul_le_mul_of_nonneg_right hR (sqrt_nonneg (Fintype.card Q)))
  have h2 : ∑ j, (|v j|+h)^2 ≤ (r+sqrt (Fintype.card Q)*h)^2 := by
    have he : (∑ j, (|v j|+h)^2) = (∑ j, (v j)^2) + 2*h*(∑ j, |v j|) + (Fintype.card Q:ℝ)*h^2 := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      have hh' : (Fintype.card Q:ℝ)*h^2 = ∑ _ : Q, h^2 := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [hh',← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      nlinarith only [sq_abs (v j)]
    rw [he]
    nlinarith only [hv,mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hh.le),
      congrArg (fun z : ℝ => z*h^2) (sq_sqrt hn)]
  have hProd :
      (∏ j, 2*h*densityLower τ (v j) h) =
        ((2*h) * (sqrt (2*π*(τ:ℝ)^2))⁻¹)^(Fintype.card Q) *
        exp (-(∑ j, (|v j|+h)^2)/(2*(τ:ℝ)^2)) := by
    simp only [densityLower,←mul_assoc,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
    rw [← Real.exp_sum,← Finset.sum_div,Finset.sum_neg_distrib]
    rw [mul_pow,mul_pow]
  refine le_trans (b:=ENNReal.ofReal (∏ j, 2*h*densityLower τ (v j) h)) ?_ ?_
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [hProd]
    unfold cubeMassLower
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h2) hg.le)
  · rw [iidGaussian,cube,Measure.pi_pi,ENNReal.ofReal_prod_of_nonneg]
    · exact Finset.prod_le_prod' fun j _ => interval_mass hτ (v j) hh
    · intro _ _
      unfold densityLower
      positivity

end
end MAIS.SelectionGaussianQuantitative
#print axioms MAIS.SelectionGaussianQuantitative.cube_mass
