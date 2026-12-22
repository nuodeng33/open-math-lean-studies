module

public import ShiftProfiles.Rounding

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open SecondTerm Filter

variable {c γ C β δ u x : ℝ} {l j m : ℕ}

namespace Frame

lemma limit_size (f : Frame γ C β δ l j m u x) (h : Choice c γ C β δ l j) :
    0 < limit C x u ∧ C*(x*u^11) ≤ limit C x u ∧
      (limit C x u:ℝ) ≤ (C+1)*(x*u^11) := by
  have hx := f.amount
  have ht := f.pos
  have cp := h.large
  have lower : C*x*u^11 ≤ limit C x u := Nat.le_ceil _
  have upper : (limit C x u:ℝ) < C*x*u^11+1 := Nat.ceil_lt_add_one (by positivity)
  have pos : 0 < (limit C x u:ℝ) := lt_of_lt_of_le (by positivity) lower
  exact ⟨by exact_mod_cast pos,by linarith only [lower],by linarith only [upper,f.many 11]⟩

lemma fits (f : Frame γ C β δ l j m u x) (h : Choice c γ C β δ l j) :
    2*(20*limit C x u + rounds u*(18*limit C x u)) ≤ skip γ m := by
  have first := mul_le_mul_of_nonneg_left (f.limit_size h).2.2
    (show 0 ≤ 20+18*(rounds u:ℝ) by positivity)
  have second := mul_le_mul_of_nonneg_right f.small
    (show 0 ≤ x*u^11 by linarith only [f.many 11])
  have third := (f.skipped h.pos).2.1
  rw [f.eq] at third
  have enough : 2*(20*(limit C x u:ℝ)+(rounds u:ℝ)*(18*(limit C x u:ℝ))) ≤ skip γ m := by
    linarith only [first,second,third]
  exact_mod_cast enough

lemma stop (f : Frame γ C β δ l j m u x) (h : Choice c γ C β δ l j) :
    (limit C x u:ℝ) < (3/2:ℝ)^rounds u * ((seed x:ℝ)-1) := by
  have hx := f.amount
  have ht := f.pos
  have first := (f.limit_size h).2.2
  have second := mul_lt_mul_of_pos_right f.gap (show 0 < x*u^11 by positivity)
  have short : x < (seed x:ℝ)+1 := Nat.lt_floor_add_one _
  have third := mul_le_mul f.ratio_limit
    (show x/2 ≤ (seed x:ℝ)-1 by linarith only [short,f.enough]) (by positivity) (by positivity)
  linarith only [first,second,third]

lemma slots (f : Frame γ C β δ l j m u x) (h : Choice c γ C β δ l j) :
    (l:ℝ)*(↑(5*limit C x u:ℕ)+(reserve x u:ℝ)) <
      ((slotCap l u-(slotCap l u-j):ℕ):ℝ)*(γ*(x*u^11)) := by
  rw [Nat.sub_sub_self f.index,Nat.cast_mul,Nat.cast_ofNat]
  have hx := f.amount
  have ht := f.pos
  have le : 5*(limit C x u:ℝ)+reserve x u ≤ (5*(C+1)+4)*(x*u^11) := by
    linarith only [(f.limit_size h).2.2,f.reserve_size.2.1,f.powers (by decide : 9 ≤ 11)]
  linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) l),
    mul_lt_mul_of_pos_right h.bias (show 0 < x*u^11 by positivity)]

lemma available (f : Frame γ C β δ l j m u x) (h : Choice c γ C β δ l j) :
    4*(m:ℝ)*(x*u^11) ≤ (skip γ m:ℝ)*limit C x u := by
  have hx := f.amount
  have ht := f.pos
  have cp := h.large
  have le := mul_le_mul (f.skipped h.pos).2.1 (f.limit_size h).2.1 (by positivity) (by positivity)
  have fee := mul_le_mul_of_nonneg_right h.credit (show 0 ≤ (m:ℝ)*(x*u^11) by positivity)
  linarith only [le,fee]

end Frame

end
end MultiplicationBudget.ShiftProfiles
