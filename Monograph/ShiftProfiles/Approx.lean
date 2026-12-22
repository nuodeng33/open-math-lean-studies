module

public import ShiftProfiles.Limits

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open SecondTerm Filter

variable {c γ C β δ u x : ℝ} {l j m r : ℕ}

namespace Frame

lemma unit (f : Frame γ C β δ l j m u x) : (m:ℝ)/u = x*u^11 := by
  rw [f.eq,div_eq_iff f.pos.ne']
  ring

lemma scale (f : Frame γ C β δ l j m u x) : (m:ℝ)^2/u = (m:ℝ)*(x*u^11) := by
  rw [sq,mul_div_assoc,f.unit]

lemma near (f : Frame γ C β δ l j m u x) (hc : c < 1/2)
    (large : (m:ℝ)^2-c*(m:ℝ)^2/u ≤ r) : (m:ℝ)^2 ≤ 2*r := by
  rw [mul_div_assoc,f.scale] at large
  have scale := mul_le_mul_of_nonneg_left (f.powers (by decide : 11 ≤ 12))
    (Nat.cast_nonneg (α := ℝ) m)
  have pos : 0 ≤ (m:ℝ)*(x*u^11) := mul_nonneg (Nat.cast_nonneg _) (by linarith only [f.many 11])
  rw [←f.eq] at scale
  linarith only [large,scale,mul_le_mul_of_nonneg_right hc.le pos]

lemma upper (f : Frame γ C β δ l j m u x) (hr : r ≤ totalCost m) :
    2*(r:ℝ)+1 ≤ (m:ℝ)^2*u := by
  have bound : (r:ℝ) ≤ totalCost m := by exact_mod_cast hr
  rw [cost_real] at bound
  have big : 16 ≤ (m:ℝ) := by
    rw [f.eq]
    have := f.powers (by decide : 1 ≤ 12)
    rw [pow_one] at this
    nlinarith only [this,f.enough,f.large]
  nlinarith only [bound,big,mul_le_mul_of_nonneg_left f.large (sq_nonneg (m:ℝ)),
    sq_nonneg ((m:ℝ)-8)]

lemma paid (f : Frame γ C β δ l j m u x) (h : Choice c γ C β δ l j)
    (hc : c < 1/2) (hr : r ≤ totalCost m) (large : (m:ℝ)^2-c*(m:ℝ)^2/u ≤ r) :
    2*(totalCost m-r) ≤ skip γ m*limit C x u := by
  rw [mul_div_assoc,f.scale] at large
  have four := mul_le_mul_of_nonneg_left (f.many 11) (Nat.cast_nonneg (α := ℝ) m)
  have pos : 0 ≤ (m:ℝ)*(x*u^11) := by linarith only [four,f.m_large]
  have total : 2*((totalCost m:ℝ)-r) ≤ (skip γ m:ℝ)*limit C x u := by
    rw [cost_real]
    linarith only [large,four,f.m_large,mul_le_mul_of_nonneg_right hc.le pos,f.available h]
  rw [←Nat.cast_sub hr] at total
  exact_mod_cast total

end Frame

end
end MultiplicationBudget.ShiftProfiles
