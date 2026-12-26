module

public import TR03.CofStationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Cof
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Sq ι} {C : Finset ι} {r : ℕ}
  {i : ι}

/-! The row-wise stationary constraints imply a dimension bound by one
choice of test perturbation. Zero-mass coordinates require no division. -/

theorem scalar_test (r T F A v g : ℝ) (hr : 1 < r) (ht : r+2 < T) (hf : 0 < F)
    (ha : 0 ≤ A) (hg : 0 ≤ g)
    (h : ∀ z : ℝ, T*(A - F*v^2) ≤ (r+1)*A*(1-2*z*v+z^2*g)) :
    (T-(r+1))*(2*r*A-r^2*F*v^2) ≤ (T-4)*A + (4*F/(r+1))*g := by
  have hc : 0 < r+1 := by linarith
  have hu : 0 < T-(r+1) := by linarith
  by_cases hz : A = 0
  · subst A
    rw [mul_zero,zero_sub,mul_zero,zero_add]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hu.le (neg_nonpos.mpr (by positivity)))
      (by positivity)
  have hp := lt_of_le_of_ne ha (Ne.symm hz)
  have hv : 0 < v^2 := by
    by_contra! hh
    have hh' := le_antisymm hh (sq_nonneg v)
    have hh₀ := h 0
    rw [hh'] at hh₀
    linarith only [hh₀,mul_pos hu hp]
  have he := h (2 * v * F / ((r+1)*A))
  field_simp at he
  apply le_of_mul_le_mul_left _ (mul_pos hf hv)
  field_simp
  apply le_of_mul_le_mul_left _ hf
  linarith only [he,mul_nonneg (mul_nonneg hu.le hc.le) (sq_nonneg (A-r*F*v^2))]

omit [DecidableEq ι] in
theorem sum_test {F r T : ℝ} (hr : 1 < r) (ht : r+2 < T) (hf : 0 < F)
    {A g v : ι → ℝ} (ha : ∀ i, 0 ≤ A i) (hg : ∀ i, 0 ≤ g i)
    (hm : ∑ i, A i = r*F) (hn : normSq v = 1)
    (hl : ∑ i, g i ≤ r*(r+1)/2)
    (h : ∀ i (z : ℝ), T*(A i - F*(v i)^2) ≤ (r+1)*A i*(1-2*z*v i+z^2*g i)) :
    False := by
  have hp : 0 < r+1 := by linarith
  have he := sum_le_sum (s := univ) fun i _ => scalar_test r T F (A i) (v i) (g i)
    hr ht hf (ha i) (hg i) (h i)
  unfold normSq at hn
  rw [← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,
    hm,hn] at he
  have hu : 4*F/(r+1)*(∑ i, g i) ≤ 2*F*r := by
    apply le_trans (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 4*F/(r+1)))
    field_simp
    nlinarith
  have hw := mul_pos (mul_pos (mul_pos (sub_pos.mpr ht) (sub_pos.mpr hr))
      (show 0 < r by linarith)) hf
  linarith only [he,hu,hw]

end TR03.Cof
