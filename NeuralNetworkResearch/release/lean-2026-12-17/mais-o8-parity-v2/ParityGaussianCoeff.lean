import ParityGaussianRelative
/-! # Exact comparison coefficients and choice of the tolerance (7) -/
noncomputable section
namespace MAIS.CoinLine.ParityGaussian
open MeasureTheory Set Real Filter
open scoped Topology ENNReal


def D (q : ℝ) := (1+q)*(3-q)/(1-q^2)
def bandPos (d : ℝ) := 1+d
def bandNeg (d q : ℝ) := (1-d)/((1+d)^2*q^2)
def jacNeg (d q : ℝ) := 1/((1-d)*q)
def cPos (d : ℝ) := (Real.sqrt (1+d))⁻¹^3
def cNeg (d q : ℝ) := (1+d)^3*q^2/((1-d)*(Real.sqrt (1-d))^3)

theorem D_lower {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) : 3 ≤ D q := by
  have hu : 0 < 1-q^2 := by nlinarith only [mul_pos (sub_pos.mpr hq') (show 0<1+q by positivity)]
  unfold D
  apply (le_div_iff₀ hu).mpr
  nlinarith only [sq_nonneg q,hq]

theorem compare_constants {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    ∃ d : ℝ, 0 < d ∧ d < 1/2 ∧ cNeg d q < cPos d := by
  have hp : ContinuousAt cPos 0 := by unfold cPos;fun_prop (disch := norm_num)
  have hn : ContinuousAt (fun d => cNeg d q) 0 := by unfold cNeg;fun_prop (disch := norm_num)
  have hpos : cPos 0 = 1 := by norm_num [cPos]
  have hneg : cNeg 0 q = q^2 := by norm_num [cNeg]
  have hy : cNeg 0 q < cPos 0 := by rw [hpos,hneg];nlinarith only [mul_pos (sub_pos.mpr hq') (show 0<1+q by positivity)]
  have ht : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 (0:ℝ)) := nhdsWithin_le_nhds
  have he := ((hn.tendsto.comp ht).eventually_lt (hp.tendsto.comp ht) hy)
  have hcases : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d ∧ d < 1/2 ∧ cNeg d q < cPos d := by
    filter_upwards [he,self_mem_nhdsWithin,ht.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
      with d ha hb hc using ⟨hb,hc,ha⟩
  exact hcases.exists

theorem coeff_pos {d a : ℝ} (hd : 0 < d) (ha : 0 < a) :
    moment 2 (bandPos d*a) = cPos d*moment 2 a :=
  radial_scale_const ha (by unfold bandPos;positivity) 2

theorem coeff_neg {d q a : ℝ} (hd : 0 < d) (hd' : d < 1/2) (hq : 0 < q) (ha : 0 < a) :
    jacNeg d q*moment 2 (bandNeg d q*a) = cNeg d q*moment 2 a := by
  have hu : 0 < 1-d := by linarith
  have hv : 0 < (1+d)*q := by positivity
  have hr : 0 < bandNeg d q := by unfold bandNeg; positivity
  rw [radial_scale_const ha hr]
  have hsq : Real.sqrt (bandNeg d q) = Real.sqrt (1-d)/((1+d)*q) := by
    unfold bandNeg
    rw [Real.sqrt_div hu.le,←mul_pow,Real.sqrt_sq hv.le]
  rw [hsq,inv_div,div_pow]
  unfold jacNeg cNeg
  have hs := (Real.sqrt_pos.mpr hu).ne'
  field_simp
  ring

theorem cNeg_mono {d q q' : ℝ} (hd : 0 < d) (hd' : d < 1/2) (hq : 0 ≤ q) (h : q ≤ q') :
    cNeg d q ≤ cNeg d q' := by
  have hu : 0 < 1-d := by linarith
  unfold cNeg
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq h 2) (by positivity)) (by positivity)


theorem sqr_cubed {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x)^3 = x^(3/2:ℝ) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hx]
  congr 1
  norm_num

theorem eq7_equiv {d q : ℝ} (hd : 0 < d) (hd' : d < 1/2) :
    (q^2*(1+d)^3/(1-d)*(((1+d)/(1-d))^(3/2:ℝ)) < 1) ↔ cNeg d q < cPos d := by
  have h₁ : 0 < 1+d := by positivity
  have h₂ : 0 < 1-d := by linarith
  have hs : 0 < Real.sqrt (1+d) := Real.sqrt_pos.mpr h₁
  have ht : 0 < Real.sqrt (1-d) := Real.sqrt_pos.mpr h₂
  rw [Real.div_rpow h₁.le h₂.le,←sqr_cubed h₁.le,←sqr_cubed h₂.le]
  have hS : 0 < (Real.sqrt (1+d))^3 := pow_pos hs 3
  rw [show q^2*(1+d)^3/(1-d)*((Real.sqrt (1+d))^3/(Real.sqrt (1-d))^3) =
       cNeg d q*(Real.sqrt (1+d))^3 by unfold cNeg;field_simp]
  rw [←lt_div_iff₀ hS, one_div, cPos, inv_pow]

theorem original_tolerance {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    ∃ d : ℝ, 0 < d ∧ d < 1/2 ∧
       q^2*(1+d)^3/(1-d)*(((1+d)/(1-d))^(3/2:ℝ)) < 1 := by
  obtain ⟨d,h₁,h₂,h₃⟩ := compare_constants hq hq'
  exact ⟨d,h₁,h₂,(eq7_equiv h₁ h₂).mpr h₃⟩

#print axioms coeff_neg
#print axioms original_tolerance


end MAIS.CoinLine.ParityGaussian
