module

public import AQuadric.Twelve

/-! A-QUADRIC-INFINITY. Check the successive quotient and residue coordinates by monic polynomial division. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input
open Polynomial
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜)

def ZQ := d.DQ /ₘ d.four

lemma ZQ_degree : (d.ZQ).natDegree = 8 := by
  rw [ZQ,natDegree_divByMonic _ d.four_top.1,d.four_top.2,d.DQ_degree]

lemma ZQ_step (i : ℕ) : (d.ZQ).coeff i = (d.DQ).coeff (i+4) -
    d.a*(d.ZQ).coeff (i+2) - d.b*(d.ZQ).coeff (i+3) :=
  d.recurrence _ i

lemma ZQ_high (i : ℕ) (h : 8 < i) : (d.ZQ).coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (d.ZQ_degree.trans_lt h)

lemma ZQ8 : (d.ZQ).coeff 8 = 1 := by
  rw [ZQ_step,
    show (8:ℕ)+4 = 12 from rfl,
    show (8:ℕ)+2 = 10 from rfl,
    show (8:ℕ)+3 = 11 from rfl,
    d.ZQ_high 10 (by decide),
    d.ZQ_high 11 (by decide),
    d.DQ12]
  norm_num

lemma ZQ7 : (d.ZQ).coeff 7 = 0 := by
  rw [ZQ_step,
    show (7:ℕ)+4 = 11 from rfl,
    show (7:ℕ)+2 = 9 from rfl,
    show (7:ℕ)+3 = 10 from rfl,
    d.ZQ_high 9 (by decide),
    d.ZQ_high 10 (by decide),
    d.DQ11]
  norm_num

lemma ZQ6 : (d.ZQ).coeff 6 = d.Z6 := by
  rw [ZQ_step,
    show (6:ℕ)+4 = 10 from rfl,
    show (6:ℕ)+2 = 8 from rfl,
    show (6:ℕ)+3 = 9 from rfl,
    d.ZQ8,
    d.ZQ_high 9 (by decide),
    d.DQ10]
  unfold Z6 D10
  ring

lemma ZQ5 : (d.ZQ).coeff 5 = d.Z5 := by
  rw [ZQ_step,
    show (5:ℕ)+4 = 9 from rfl,
    show (5:ℕ)+2 = 7 from rfl,
    show (5:ℕ)+3 = 8 from rfl,
    d.ZQ7,
    d.ZQ8,
    d.DQ9]
  unfold Z5 D9
  ring

def Z4 :=
  (d.S 12) - 2*(d.S 14)*d.a + 3*d.a^2

lemma ZQ4 : (d.ZQ).coeff 4 = d.Z4 := by
  rw [ZQ_step,
    show (4:ℕ)+4 = 8 from rfl,
    show (4:ℕ)+2 = 6 from rfl,
    show (4:ℕ)+3 = 7 from rfl,
    d.ZQ6,
    d.ZQ7,
    d.DQ8]
  unfold Z4 Z6 D8
  ring

lemma ZQ3 : (d.ZQ).coeff 3 = d.Z3 := by
  rw [ZQ_step,
    show (3:ℕ)+4 = 7 from rfl,
    show (3:ℕ)+2 = 5 from rfl,
    show (3:ℕ)+3 = 6 from rfl,
    d.ZQ5,
    d.ZQ6,
    d.DQ7]
  unfold Z3 Z5 Z6 D7
  ring

def Z2 :=
  (d.S 10) - 2*(d.S 12)*d.a - 2*(d.S 13)*d.b + 3*(d.S 14)*d.a^2 - 4*d.a^3 + 3*d.b^2

lemma ZQ2 : (d.ZQ).coeff 2 = d.Z2 := by
  rw [ZQ_step,
    show (2:ℕ)+4 = 6 from rfl,
    show (2:ℕ)+2 = 4 from rfl,
    show (2:ℕ)+3 = 5 from rfl,
    d.ZQ4,
    d.ZQ5,
    d.DQ6]
  unfold Z2 Z4 Z5 D6
  ring

def Z1 :=
  -2*(d.S 11)*d.a - 2*(d.S 12)*d.b + 3*(d.S 13)*d.a^2 + 6*(d.S 14)*d.a*d.b + (d.S 9) -
    12*d.a^2*d.b

lemma ZQ1 : (d.ZQ).coeff 1 = d.Z1 := by
  rw [ZQ_step,
    show (1:ℕ)+4 = 5 from rfl,
    show (1:ℕ)+2 = 3 from rfl,
    show (1:ℕ)+3 = 4 from rfl,
    d.ZQ3,
    d.ZQ4,
    d.DQ5]
  unfold Z1 Z3 Z4 D5
  ring

theorem ZQ_residue : (d.DQ %ₘ d.four).coeff 3 = d.B := by
  rw [residue_four, ←ZQ, d.ZQ1, d.ZQ2, d.DQ3]
  unfold Z1 Z2 B D3
  ring

end Input

end
end MultiplicationBudget.AQuadric
