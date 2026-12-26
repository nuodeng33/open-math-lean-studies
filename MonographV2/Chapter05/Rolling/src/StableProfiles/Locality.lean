module

public import StableProfiles.Deviation

@[expose] public section
namespace MultiplicationBudget.StableProfiles
open ReverseBounds LocalFlags Finset MeasureTheory
noncomputable section

namespace Row

def close (p q : Row) := |p.y-q.y| ≤ 2

def toll (p q : Row) := if |p.y-q.y| ≤ 2 then p.h else 0

def excess (p q : Row) :=
  if 1/2 ≤ p.x then 2*min (p.E q) (1-p.E q) else q.dev p

variable (p q : Row)

lemma E_before (le : q.y ≤ p.y-2) : p.E q = 0 :=
  q.density.disjoint (y := p.y) (x := p.x) p.range.2 (by linarith only [le,p.range.1])

lemma close_flip : p.close q ↔ q.close p := by
  unfold close
  rw [abs_sub_comm]

lemma toll_of_close (h : p.close q) : p.toll q = p.h := ite_eq_left h

lemma toll_nonneg : 0 ≤ p.toll q := by
  unfold toll
  split
  · exact p.height
  exact le_rfl

lemma E_far (far : ¬p.close q) : p.E q = 0 := by
  unfold close at far
  rw [abs_le,not_and_or,not_le,not_le] at far
  rcases far with left|right
  · rw [p.flip]
    exact q.E_before p (by linarith only [left])
  exact p.E_before q (by linarith only [right])

lemma reverse_le : q.dev p ≤ p.excess q := by
  unfold excess
  split
  · rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),p.flip]
    exact le_min (q.dev_small p) (q.dev_large p)
  exact le_rfl

lemma excess_nonneg : 0 ≤ p.excess q := (q.dev_nonneg p).trans (p.reverse_le q)

lemma forward_le (wide : 1/2 ≤ p.x) : p.dev q ≤ p.excess q := by
  rw [excess,ite_eq_left wide,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact le_min (p.dev_small q) (p.dev_large q)

lemma excess_zero (e : p.E q = 0) : p.excess q = 0 := by
  refine le_antisymm ?_ (p.excess_nonneg q)
  rw [excess]
  split
  · rw [e]
    norm_num
  rw [p.flip] at e
  linarith only [e,q.dev_small p]

lemma charge_zero (zero : p.E q = 0) :
    p.E q + p.excess q/2 - p.toll q ≤ 0 := by
  rw [p.excess_zero q zero,zero]
  linarith only [p.toll_nonneg q]

end Row

end
end MultiplicationBudget.StableProfiles
