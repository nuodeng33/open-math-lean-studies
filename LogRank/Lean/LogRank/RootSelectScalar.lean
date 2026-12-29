module

public import LogRank.RootPriceStep
public import LogRank.StatePickGap

/-! A quantitative tangent inequality for the two-thirds power, including singular coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open StatePick Real BinaryGrowth Angle RootPrice
variable {t c s ε δ l : ℝ}


theorem scalar {x y a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hx : a^3 = x) (hy : d^3 = y) :
    (√y - √x)^2 ≤ x + 2*y - 3*a*d^2 := by
  have hp := tangent (Real.sqrt_nonneg d) (Real.sqrt_nonneg a)
  have hh := mul_le_mul_of_nonneg_left hp (pow_nonneg (Real.sqrt_nonneg d) 3)
  have hh' (z : ℝ) (hz : 0 ≤ z) : √(z^3) = (√z)^3 := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg z) 3),← pow_mul,
      Nat.mul_comm, pow_mul,Real.sq_sqrt hz]
  rw [← hx,← hy,hh' d hd,hh' a ha]
  have hd' : d^3 = (√d)^3*(√d)^3 := by
    rw [← mul_pow,Real.mul_self_sqrt hd]
  rw [hd',show a^3 = (√a)^3*(√a)^3 by rw [← mul_pow,Real.mul_self_sqrt ha],
    show 3*a*d^2 = 3*(√a)^2*((√d)^2)^2 by rw [Real.sq_sqrt ha,Real.sq_sqrt hd]]
  linarith only [hh]

theorem weighted {x y a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hx : a^3 = x) (hy : d^3 = y) (hc : 0 ≤ c) (hz : a = 0 → c*y = 0) :
    c * (a⁻¹ * (√y - √x)^2) ≤ c * a^2 + 2 * (c * (a⁻¹ * y)) - 3 * (c * d^2) := by
  rcases ha.eq_or_lt with he|he
  · rcases mul_eq_zero.mp (hz he.symm) with h|h
    · simp [h]
    have hv : d = 0 := eq_zero_of_pow_eq_zero (hy.trans h)
    simp [← he,hv]
  have hu := mul_le_mul_of_nonneg_left (scalar ha hd hx hy)
    (mul_nonneg hc (inv_nonneg.mpr ha))
  rw [← mul_assoc]
  refine hu.trans_eq ?_
  rw [← hx]
  field_simp

end LogRank.RootSelect
