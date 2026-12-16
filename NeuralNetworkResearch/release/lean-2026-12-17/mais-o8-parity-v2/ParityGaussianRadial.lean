import ParityTail
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # Exact radial integral and uniform relative truncation for (10)-(11) -/
noncomputable section
namespace MAIS.CoinLine.ParityGaussian
open MeasureTheory Set Real Filter
open scoped Topology ENNReal

def kernel (k : ℕ) (b r : ℝ) := r^k * exp (-b*r^2)
def moment (k : ℕ) (b : ℝ) : ℝ := ∫ r in Ioi (0:ℝ), kernel k b r
def head (k : ℕ) (b R : ℝ) : ℝ := ∫ r in Ioo (0:ℝ) R, kernel k b r
def tail (k : ℕ) (b R : ℝ) : ℝ := ∫ r in Ioi R, kernel k b r


variable {b a R : ℝ} {k : ℕ}

theorem integrable_radial (hb : 0 < b) (k : ℕ) :
    IntegrableOn (kernel k b) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (by linarith [Nat.cast_nonneg (α:=ℝ) k] : -1 < (k:ℝ))
  simpa only [kernel,Real.rpow_natCast] using h

theorem radial_nonneg (b : ℝ) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ kernel k b r :=
  mul_nonneg (pow_nonneg hr k) (exp_pos _).le

theorem moment_pos (hb : 0 < b) (k : ℕ) : 0 < moment k b := by
  unfold moment
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] kernel k b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact radial_nonneg b k hx.le
  apply (integral_pos_iff_support_of_nonneg_ae hn (integrable_radial hb k)).mpr
  have h : Ioi (0:ℝ) ⊆ Function.support (kernel k b) := by
    intro x hx
    exact (mul_pos (pow_pos hx _) (exp_pos _)).ne'
  exact ((by simp [Measure.restrict_apply measurableSet_Ioi] :
    0 < volume.restrict (Ioi (0:ℝ)) (Ioi 0))).trans_le (measure_mono h)

theorem radial_scale (hb : 0 < b) (k : ℕ) :
    moment k b = (Real.sqrt b)⁻¹^(k+1)*moment k 1 := by
  have hs := Real.sqrt_pos.mpr hb
  have hx (r : ℝ) : kernel k 1 (Real.sqrt b*r) = (Real.sqrt b)^k*kernel k b r := by
    unfold kernel
    rw [mul_pow,mul_pow,Real.sq_sqrt hb.le,neg_mul,one_mul]
    ring
  have hl := integral_comp_mul_left_Ioi (kernel k 1) 0 hs
  simp only [hx,mul_zero,smul_eq_mul,integral_const_mul] at hl
  apply (mul_left_cancel₀ (pow_ne_zero k hs.ne'))
  change (Real.sqrt b)^k * moment k b = (Real.sqrt b)⁻¹ * moment k 1 at hl
  rw [hl,pow_succ,inv_pow]
  rw [mul_assoc,←mul_assoc ((Real.sqrt b)^k),mul_inv_cancel₀ (pow_ne_zero k hs.ne'),one_mul]

theorem radial_scale_const (hb : 0 < b) (ha : 0 < a) (k : ℕ) :
    moment k (a*b) = (Real.sqrt a)⁻¹^(k+1)*moment k b := by
  rw [radial_scale (mul_pos ha hb),radial_scale hb,Real.sqrt_mul ha.le,mul_inv,mul_pow]
  ring

theorem moment3_eq (hb : 0 < b) :
    moment 3 b = ((Real.sqrt b)⁻¹*(moment 3 1/moment 2 1))*moment 2 b := by
  have he : moment 2 1 ≠ 0 := (moment_pos zero_lt_one 2).ne'
  rw [radial_scale hb 3,radial_scale hb 2]
  rw [pow_succ ((Real.sqrt b)⁻¹) 3]
  have ht : moment 3 1 / moment 2 1 * moment 2 1 = moment 3 1 := div_mul_cancel₀ _ he
  calc
    _ = (Real.sqrt b)⁻¹ * (Real.sqrt b)⁻¹^3 * (moment 3 1 / moment 2 1 * moment 2 1) := by rw [ht]; ring
    _ = _ := by ring

theorem head_add_tail (hb : 0 < b) (hR : 0 < R) (k : ℕ) :
    head k b R + tail k b R = moment k b := by
  have hu : Ioc (0:ℝ) R ∪ Ioi R = Ioi (0:ℝ) := by
    ext r
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · exact fun h => h.elim And.left (hR.trans ·)
    · exact fun h => (le_or_gt r R).elim (fun h' => Or.inl ⟨h,h'⟩) Or.inr
  have hd : Disjoint (Ioc (0:ℝ) R) (Ioi R) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.not_ge h₁.2
  have hi := integrable_radial hb k
  unfold head tail moment
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,←setIntegral_union hd measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hR.le)),hu]

theorem tail_exp (hb : 0 < b) (hR : 0 < R) :
    tail 2 b R ≤ (Real.sqrt 2)^3 * exp (-(b/2)*R^2)*moment 2 b := by
  have he : tail 2 b R ≤ exp (-(b/2)*R^2)*moment 2 (b/2) := by
    unfold tail moment
    calc
      _ ≤ ∫ r in Ioi R, exp (-(b/2)*R^2)*kernel 2 (b/2) r := by
        apply integral_mono_ae ((integrable_radial hb 2).mono_set (Ioi_subset_Ioi hR.le))
          (((integrable_radial (by linarith : 0<b/2) 2).const_mul _).mono_measure
            (Measure.restrict_mono (Ioi_subset_Ioi hR.le) le_rfl))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        unfold kernel
        rw [mul_left_comm,←exp_add]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [exp_le_exp]
        change R < r at hr
        have ht := pow_le_pow_left₀ hR.le hr.le 2
        linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ b/2 by positivity)]
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (integrable_radial (by linarith : 0<b/2) 2)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; exact radial_nonneg _ _ hr.le)
          (Filter.Eventually.of_forall (Ioi_subset_Ioi hR.le))) (exp_pos _).le
  have hh : moment 2 (b/2) = (Real.sqrt 2)^3*moment 2 b := by
    have h := radial_scale_const (a:=(2:ℝ)) (b:=b/2) (by positivity) (by norm_num) 2
    rw [show (2:ℝ)*(b/2)=b by ring] at h
    rw [h,←mul_assoc,←mul_pow,mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)),one_pow,one_mul]
  linarith only [he, congrArg (fun x => exp (-(b/2)*R^2)*x) hh]

#print axioms radial_scale
#print axioms tail_exp


end MAIS.CoinLine.ParityGaussian
