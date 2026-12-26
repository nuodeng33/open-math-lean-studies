module

public import AQuadric.Eight

/-! A-QUADRIC-INFINITY. Check the successive quotient and residue coordinates by monic polynomial division. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input
open Polynomial
variable {𝕜 : Type*} [Field 𝕜] (d : Input 𝕜)

def OQ := d.ZQ /ₘ d.four

lemma OQ_degree : (d.OQ).natDegree = 4 := by
  rw [OQ,natDegree_divByMonic _ d.four_top.1,d.four_top.2,d.ZQ_degree]

lemma OQ_step (i : ℕ) : (d.OQ).coeff i = (d.ZQ).coeff (i+4) -
    d.a*(d.OQ).coeff (i+2) - d.b*(d.OQ).coeff (i+3) :=
  d.recurrence _ i

lemma OQ_high (i : ℕ) (h : 4 < i) : (d.OQ).coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (d.OQ_degree.trans_lt h)

lemma OQ4 : (d.OQ).coeff 4 = 1 := by
  rw [OQ_step,
    show (4:ℕ)+4 = 8 from rfl,
    show (4:ℕ)+2 = 6 from rfl,
    show (4:ℕ)+3 = 7 from rfl,
    d.OQ_high 6 (by decide),
    d.OQ_high 7 (by decide),
    d.ZQ8]
  norm_num

lemma OQ3 : (d.OQ).coeff 3 = 0 := by
  rw [OQ_step,
    show (3:ℕ)+4 = 7 from rfl,
    show (3:ℕ)+2 = 5 from rfl,
    show (3:ℕ)+3 = 6 from rfl,
    d.OQ_high 5 (by decide),
    d.OQ_high 6 (by decide),
    d.ZQ7]
  norm_num

def O2 :=
  (d.S 14) - 3*d.a

lemma OQ2 : (d.OQ).coeff 2 = d.O2 := by
  rw [OQ_step,
    show (2:ℕ)+4 = 6 from rfl,
    show (2:ℕ)+2 = 4 from rfl,
    show (2:ℕ)+3 = 5 from rfl,
    d.OQ4,
    d.OQ_high 5 (by decide),
    d.ZQ6]
  unfold O2 Z6
  ring

def O1 :=
  (d.S 13) - 3*d.b

lemma OQ1 : (d.OQ).coeff 1 = d.O1 := by
  rw [OQ_step,
    show (1:ℕ)+4 = 5 from rfl,
    show (1:ℕ)+2 = 3 from rfl,
    show (1:ℕ)+3 = 4 from rfl,
    d.OQ3,
    d.OQ4,
    d.ZQ5]
  unfold O1 Z5
  ring

theorem OQ_residue : (d.ZQ %ₘ d.four).coeff 3 = d.T := by
  rw [residue_four, ←OQ, d.OQ1, d.OQ2, d.ZQ3]
  unfold O1 O2 T Z3
  ring

end Input

end
end MultiplicationBudget.AQuadric
