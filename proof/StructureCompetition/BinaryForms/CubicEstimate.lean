module

public import StructureCompetition.BinaryForms.DiagonalOrbit

/-! A direct squared evaluation estimate for the three identical neighbors of a diagonal cubic entry. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {a x y b s δ : ℝ}

theorem cubic_tail (hx : |x|≤δ) (hy : |y|≤δ) (hb : |b|≤2) :
    -(5*δ^3)≤3*y*x^2+b*x^3 := by
  have hd := (abs_nonneg _).trans hx
  have h₁ : |3*y*x^2|≤3*δ^3 := by
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ)≤3))
      (pow_le_pow_left₀ (abs_nonneg _) hx 2) (by positivity) (by positivity)).trans_eq (by ring)
  have h₂ : |b*x^3|≤2*δ^3 := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul hb (pow_le_pow_left₀ (abs_nonneg _) hx 3) (by positivity) (by norm_num)
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1]

theorem cubic_denominator (hx : |x|≤δ) (hs : 0≤s) (hu : s≤1+δ) (hd : δ≤1) :
    s^2*(1+x^2)^3≤s^2+3*x^2+25*δ^3 := by
  have hp := (abs_nonneg _).trans hx
  have hv : δ*x^2≤δ^3 := by
    rw [←sq_abs,show δ^3=δ*δ^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 2) hp
  have h₁ : s^2≤1+3*δ := by
    linarith only [pow_le_pow_left₀ hs hu 2,mul_le_of_le_one_right hp hd]
  have h₂ : s^2≤4 := by linarith only [h₁,hd]
  have h₃ : x^4≤δ^3 := by
    rw [←abs_of_nonneg (show 0≤x^4 by positivity),abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx 4).trans (pow_le_pow_of_le_one hp hd (by decide))
  have h₄ : x^6≤δ^3 := by
    rw [←abs_of_nonneg (show 0≤x^6 by positivity),abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx 6).trans (pow_le_pow_of_le_one hp hd (by decide))
  linarith only [hv,mul_le_mul_of_nonneg_right h₁ (sq_nonneg x),
    mul_le_mul h₂ h₃ (by positivity) (by norm_num),mul_le_mul h₂ h₄ (by positivity) (by norm_num)]

theorem cubic_probe (hx : |x|≤δ) (hy : |y|≤δ) (hb : |b|≤2)
    (ha : |a-1|≤δ) (hs : 0≤s) (hu : s≤1+δ) (hd : δ≤1)
    (ht : (a+3*x^2+3*y*x^2+b*x^3)^2≤s^2*(1+x^2)^3) :
    a^2+3*x^2≤s^2+51*δ^3 := by
  have hp := (abs_nonneg _).trans hx
  have h₀ := abs_le.mp ha
  have h₁ : 0≤a := by linarith only [h₀.1,hd]
  have h₂ : a≤2 := by linarith only [h₀.2,hd]
  have hv : δ*x^2≤δ^3 := by
    rw [←sq_abs,show δ^3=δ*δ^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 2) hp
  linarith only [ht.trans (cubic_denominator hx hs hu hd),hv,
    sq_nonneg ((a+3*x^2+3*y*x^2+b*x^3)-a),
    mul_le_mul_of_nonneg_left (cubic_tail hx hy hb) h₁,
    mul_le_mul_of_nonneg_right h₂ (pow_nonneg hp 3),
    mul_le_mul_of_nonneg_right h₀.1 (sq_nonneg x)]

end
end StructureCompetition.BinaryForms
