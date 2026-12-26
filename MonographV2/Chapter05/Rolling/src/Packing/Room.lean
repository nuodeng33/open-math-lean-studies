module

public import Packing.Efficient

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

namespace Scale

lemma numerical {E h m u s B R g : ℝ} (ph : 0 < h) (pu : 0 ≤ u) (pR : 0 < R)
    (size : 2*h < m) (credit : E*h*R + 10*m^2 ≤ h*m^2)
    (slots : h*u*(B+4) ≤ (h+2)*R) (gs : g*h ≤ m) (ss : s*R ≤ m) :
    E + (m/R)^2*(u*(B+2)) < 2*(m/R)*(m-2*g-2-g-u*s) := by
  have pm : 0 < m := by linarith only [ph,size]
  field_simp
  apply lt_of_mul_lt_mul_left _ ph.le
  linarith only [mul_le_mul_of_nonneg_right credit pR.le,
    mul_le_mul_of_nonneg_right slots (sq_nonneg m),
    mul_le_mul_of_nonneg_right gs (show 0 ≤ m*R by positivity),
    mul_le_mul_of_nonneg_right ss (show 0 ≤ m*h*u by positivity),
    mul_lt_mul_of_pos_right size (show 0 < m*R by positivity)]

variable {m n r h t : ℕ}

theorem Efficient.room (e : Efficient m r h t) (hn : n ≤ m) :
    (totalCost n:ℝ)-r+n + ((m:ℝ)/steps h t)^2*((count h t:ℝ)*(spacing h+2:ℝ)) <
      2*((m:ℝ)/steps h t)*((start m h:ℝ)-2-first m h-count h t*size m h t) := by
  have eq : (start m h:ℝ) = m-2*(first m h:ℝ) := by
    rw [start,Nat.cast_sub (show 2*first m h ≤ m by have := e.first_le;omega)]
    push_cast
    rfl
  rw [eq]
  apply numerical (h := h) (by exact_mod_cast e.ph) (by positivity) (by exact_mod_cast e.positive)
    (by exact_mod_cast e.total)
  · have le : (totalCost n:ℝ)-r+n ≤ (totalCost m:ℝ)-r+m :=
      by linarith only [show (totalCost n:ℝ) ≤ totalCost m by exact_mod_cast cost_mono hn,
        show (n:ℝ) ≤ m by exact_mod_cast hn]
    exact (add_le_add_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (by positivity))
        (by positivity)) _).trans e.credit
  · exact_mod_cast spacing_fit (t := t) e.ph
  · exact_mod_cast Nat.div_mul_le_self m h
  exact_mod_cast Nat.div_mul_le_self m (steps h t)

end Scale

end
end MultiplicationBudget.Packing
