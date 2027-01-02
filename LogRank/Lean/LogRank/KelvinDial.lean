module

public import LogRank.BrookDialHalf

/-! The original dial under fixed heat. Its logarithmic derivative retains a uniform linear rate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Kelvin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {M : Matrix I (I × I) ℝ} {β : I → ℕ} {F G : FieldOf I}
    {r T s t c ε : ℝ}

def sigma (c : ℝ) (i : ℕ) (t : ℝ) := V i t * exp (c*g i t)

def rate (c : ℝ) (i : ℕ) (t : ℝ) := v i t + c * deriv (g i) t

theorem sigma_pos (c : ℝ) (i : ℕ) (t : ℝ) : 0 < sigma c i t :=
  mul_pos (V_pos _ _) (exp_pos _)

theorem v_slope (i : ℕ) (t : ℝ) :
    HasDerivAt (v i) (deriv (v i) t) t ∧ -(2*theta)*v i t ≤ deriv (v i) t := by
  let z := slow i t
  have hz : 0 < z := slow_pos i t
  have h := ((hasDerivAt_slow i t).const_mul (2*theta)).fun_div
    (((hasDerivAt_slow i t).const_add 1).fun_mul ((hasDerivAt_slow i t).const_add 2))
    (by have := slow_pos i t; positivity)
  refine ⟨h.differentiableAt.hasDerivAt,?_⟩
  unfold v
  rw [h.deriv]
  change -(2*theta)*(2*theta*z / ((1+z)*(2+z))) ≤
    (2*theta*(-2*theta*z) * ((1+z)*(2+z)) -
      2*theta*z * ((-2*theta*z)*(2+z) + (1+z)*(-2*theta*z))) / ((1+z)*(2+z))^2
  have ht := theta_pos
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem g_slope (i : ℕ) (t : ℝ) :
    HasDerivAt (g i) (deriv (g i) t) t ∧ -(2:ℝ)*g i t ≤ deriv (g i) t := by
  have h := (hasDerivAt_b i t).fun_add (v_slope i t).1
  refine ⟨h.differentiableAt.hasDerivAt,?_⟩
  unfold g
  rw [h.deriv]
  have ht : theta ≤ 1 := by norm_num [theta]
  linarith only [sq_nonneg (b i t),(v_slope i t).2,
    mul_le_mul_of_nonneg_right ht (v_pos i t).le]

theorem sigma_slope (c : ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (sigma c i) (rate c i t * sigma c i t) t := by
  apply ((hasDerivAt_V i t).fun_mul (((g_slope i t).1.const_mul c).exp)).congr_deriv
  rw [rate,sigma]
  ring

theorem rate_lower (hc : 0 ≤ c) (hc' : c ≤ 1/4) (i : ℕ) (t : ℝ) :
    g i t / 2 ≤ b i t + rate c i t := by
  have h := mul_le_mul_of_nonneg_left (g_slope i t).2 hc
  have h' := mul_le_mul_of_nonneg_right hc' (g_pos i t).le
  rw [rate]
  linarith only [h,h',show g i t = b i t + v i t from rfl]

end LogRank.Kelvin
