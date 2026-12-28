module
public import RollingFourier.ChargeSums

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset
noncomputable section

theorem logarithmic_residual_step (x y : ℝ) (hy : 0<y) (hlog : 2≤Real.log y)
    (hxy : (3/2:ℝ)*y≤x) :
    Real.log x/x ≤ Real.sqrt (2/3)*(Real.log y/y) := by
  have hx : 0<x := (by positivity : 0<(3/2:ℝ)*y).trans_le hxy
  let r := Real.sqrt (x/y)
  have hr : 0<r := Real.sqrt_pos.2 (div_pos hx hy)
  have hrsq : r^2=x/y := Real.sq_sqrt (by positivity)
  have hr1 : 1≤r := by
    have H : (1:ℝ)≤x/y := (le_div_iff₀ hy).2 (by linarith)
    simpa [r] using Real.sqrt_le_sqrt H
  have hL : Real.log x≤Real.log y*r := by
    have H : Real.log (x/y)≤2*(r-1) := by
      have hrlog := Real.log_le_sub_one_of_pos hr
      dsimp [r] at hrlog
      rw [Real.log_sqrt (by positivity)] at hrlog
      linarith
    rw [Real.log_div hx.ne' hy.ne'] at H
    nlinarith only [H,mul_nonneg (show 0≤Real.log y-2 by linarith) (show 0≤r-1 by linarith)]
  have heq : x=y*r^2 := by rw [hrsq]; field_simp
  have hrinv : 1/r≤Real.sqrt (2/3) := by
    have H : (3/2:ℝ)≤x/y := (le_div_iff₀ hy).2 hxy
    have H' : Real.sqrt (3/2:ℝ)≤r := Real.sqrt_le_sqrt H
    have H'' : 1/Real.sqrt (3/2:ℝ)=Real.sqrt (2/3) := by
      rw [one_div, ← Real.sqrt_inv]; norm_num
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) H').trans_eq H''
  calc
    _ ≤ (Real.log y*r)/x := div_le_div_of_nonneg_right hL hx.le
    _ = (1/r)*(Real.log y/y) := by rw [heq]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hrinv (by positivity)

theorem logarithmic_residual_sum (L : ℕ→ℝ) (m : ℕ)
    (hL : ∀ i, 0<L i) (hlog : ∀ i, 2≤Real.log (L i))
    (hstep : ∀ i, (3/2:ℝ)*L i≤L (i+1)) :
    (∑ i∈range m, Real.log (L i)/L i)≤
      (Real.log (L 0)/L 0)/(1-Real.sqrt (2/3)) := by
  apply geometric_charge (fun i=>Real.log (L i)/L i) m (Real.sqrt (2/3))
    (div_nonneg (by linarith [hlog 0]) (hL 0).le) (by positivity) _
  · intro i
    exact logarithmic_residual_step (L (i+1)) (L i) (hL i) (hlog i) (hstep i)
  · rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
end
end MultiplicationBudget.RollingFourier
