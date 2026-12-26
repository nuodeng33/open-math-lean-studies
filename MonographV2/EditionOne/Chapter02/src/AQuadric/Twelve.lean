module

public import AQuadric.Division

/-! A-QUADRIC-INFINITY. Check the successive quotient and residue coordinates by monic polynomial division. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input
open Polynomial
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜)

def DQ := d.target /ₘ d.four

lemma DQ_degree : (d.DQ).natDegree = 12 := by
  rw [DQ,natDegree_divByMonic _ d.four_top.1,d.four_top.2,d.target_top.2]

lemma DQ_step (i : ℕ) : (d.DQ).coeff i = (d.target).coeff (i+4) -
    d.a*(d.DQ).coeff (i+2) - d.b*(d.DQ).coeff (i+3) :=
  d.recurrence _ i

lemma DQ_high (i : ℕ) (h : 12 < i) : (d.DQ).coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (d.DQ_degree.trans_lt h)

lemma DQ12 : (d.DQ).coeff 12 = 1 := by
  rw [DQ_step,
    show (12:ℕ)+4 = 16 from rfl,
    show (12:ℕ)+2 = 14 from rfl,
    show (12:ℕ)+3 = 15 from rfl,
    d.DQ_high 14 (by decide),
    d.DQ_high 15 (by decide),
    target,
    coeff_add,
    coeff_X_pow,
    series_get]
  norm_num

lemma DQ11 : (d.DQ).coeff 11 = 0 := by
  rw [DQ_step,
    show (11:ℕ)+4 = 15 from rfl,
    show (11:ℕ)+2 = 13 from rfl,
    show (11:ℕ)+3 = 14 from rfl,
    d.DQ_high 13 (by decide),
    d.DQ_high 14 (by decide),
    target,
    coeff_add,
    coeff_X_pow,
    series_get]
  norm_num

lemma DQ10 : (d.DQ).coeff 10 = d.D10 := by
  rw [DQ_step,
    show (10:ℕ)+4 = 14 from rfl,
    show (10:ℕ)+2 = 12 from rfl,
    show (10:ℕ)+3 = 13 from rfl,
    d.DQ12,
    d.DQ_high 13 (by decide),
    target,
    coeff_add,
    coeff_X_pow,
    series_get]
  unfold D10
  norm_num

lemma DQ9 : (d.DQ).coeff 9 = d.D9 := by
  rw [DQ_step,
    show (9:ℕ)+4 = 13 from rfl,
    show (9:ℕ)+2 = 11 from rfl,
    show (9:ℕ)+3 = 12 from rfl,
    d.DQ11,
    d.DQ12,
    target,
    coeff_add,
    coeff_X_pow,
    series_get]
  unfold D9
  norm_num

lemma DQ8 : (d.DQ).coeff 8 = d.D8 := by
  rw [DQ_step,
    show (8:ℕ)+4 = 12 from rfl,
    show (8:ℕ)+2 = 10 from rfl,
    show (8:ℕ)+3 = 11 from rfl,
    d.DQ10,
    d.DQ11,
    target,
    coeff_add,
    coeff_X_pow,
    series_get]
  unfold D8 D10
  norm_num
  ring

lemma DQ7 : (d.DQ).coeff 7 = d.D7 := by
  rw [DQ_step,
    show (7:ℕ)+4 = 11 from rfl,
    show (7:ℕ)+2 = 9 from rfl,
    show (7:ℕ)+3 = 10 from rfl,
    d.DQ9,
    d.DQ10,
    target,
    coeff_add,
    coeff_X_pow,
    series_get]
  unfold D7 D9 D10
  norm_num
  ring

lemma DQ6 : (d.DQ).coeff 6 = d.D6 := by
  rw [DQ_step,
    show (6:ℕ)+4 = 10 from rfl,
    show (6:ℕ)+2 = 8 from rfl,
    show (6:ℕ)+3 = 9 from rfl,
    d.DQ8,
    d.DQ9,
    target,
    coeff_add,
    coeff_X_pow,
    series_get]
  unfold D6 D8 D9
  norm_num
  ring

lemma DQ5 : (d.DQ).coeff 5 = d.D5 := by
  rw [DQ_step,
    show (5:ℕ)+4 = 9 from rfl,
    show (5:ℕ)+2 = 7 from rfl,
    show (5:ℕ)+3 = 8 from rfl,
    d.DQ7,
    d.DQ8,
    target,
    coeff_add,
    coeff_X_pow,
    series_get]
  unfold D5 D7 D8
  norm_num
  ring

def D4 :=
  -(d.S 10)*d.a - (d.S 11)*d.b + (d.S 12)*d.a^2 + 2*(d.S 13)*d.a*d.b - (d.S 14)*d.a^3 +
    (d.S 14)*d.b^2 + (d.S 8) + d.a^4 - 3*d.a*d.b^2

lemma DQ4 : (d.DQ).coeff 4 = d.D4 := by
  rw [DQ_step,
    show (4:ℕ)+4 = 8 from rfl,
    show (4:ℕ)+2 = 6 from rfl,
    show (4:ℕ)+3 = 7 from rfl,
    d.DQ6,
    d.DQ7,
    target,
    coeff_add,
    coeff_X_pow,
    series_get]
  unfold D4 D6 D7
  norm_num
  ring

lemma DQ3 : (d.DQ).coeff 3 = d.D3 := by
  rw [DQ_step,
    show (3:ℕ)+4 = 7 from rfl,
    show (3:ℕ)+2 = 5 from rfl,
    show (3:ℕ)+3 = 6 from rfl,
    d.DQ5,
    d.DQ6,
    target,
    coeff_add,
    coeff_X_pow,
    series_get]
  unfold D3 D5 D6
  norm_num
  ring

def D2 :=
  (d.S 10)*d.a^2 + 2*(d.S 11)*d.a*d.b - (d.S 12)*d.a^3 + (d.S 12)*d.b^2 -
    3*(d.S 13)*d.a^2*d.b + (d.S 14)*d.a^4 - 3*(d.S 14)*d.a*d.b^2 + (d.S 6) - (d.S 8)*d.a -
    (d.S 9)*d.b - d.a^5 + 6*d.a^2*d.b^2

lemma DQ2 : (d.DQ).coeff 2 = d.D2 := by
  rw [DQ_step,
    show (2:ℕ)+4 = 6 from rfl,
    show (2:ℕ)+2 = 4 from rfl,
    show (2:ℕ)+3 = 5 from rfl,
    d.DQ4,
    d.DQ5,
    target,
    coeff_add,
    coeff_X_pow,
    series_get]
  unfold D2 D4 D5
  norm_num
  ring

def D1 :=
  2*(d.S 10)*d.a*d.b - (d.S 11)*d.a^3 + (d.S 11)*d.b^2 - 3*(d.S 12)*d.a^2*d.b +
    (d.S 13)*d.a^4 - 3*(d.S 13)*d.a*d.b^2 + 4*(d.S 14)*d.a^3*d.b - (d.S 14)*d.b^3 + (d.S 5) -
    (d.S 7)*d.a - (d.S 8)*d.b + (d.S 9)*d.a^2 - 5*d.a^4*d.b + 4*d.a*d.b^3

lemma DQ1 : (d.DQ).coeff 1 = d.D1 := by
  rw [DQ_step,
    show (1:ℕ)+4 = 5 from rfl,
    show (1:ℕ)+2 = 3 from rfl,
    show (1:ℕ)+3 = 4 from rfl,
    d.DQ3,
    d.DQ4,
    target,
    coeff_add,
    coeff_X_pow,
    series_get]
  unfold D1 D3 D4
  norm_num
  ring

theorem DQ_residue : (d.target %ₘ d.four).coeff 3 = d.M := by
  rw [residue_four, ←DQ, d.DQ1, d.DQ2, target, coeff_add, coeff_X_pow, series_get]
  unfold D1 D2 M
  norm_num
  ring

end Input

end
end MultiplicationBudget.AQuadric
