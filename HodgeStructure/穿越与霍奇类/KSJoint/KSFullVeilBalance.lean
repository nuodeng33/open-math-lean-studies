import KSFullVeilSlots

namespace KSVeil
open KSSeed KSOuter Finset
open scoped Matrix Manifold ContDiff
noncomputable section

theorem first (j : Bool) (x : Four → Input) :
    charge j 0 x = common j x := chart j _ _

theorem second (j : Bool) (x : Four → Input) :
    charge j 1 x = common j x := by
  rw [chart]
  have k := exchange j (x 0) (x 1) (x 2) (x 3)
  simp [table,common]
  linear_combination -k

theorem single (j : Bool) (s : Vertex) (x : Four → Input) (h : restricted s x) :
    charge j s x = common j x := by
  have atLast (i : Four) (h₁ : 4-level s ≤ i.val) :
       ∑ k, (basis s i k) • x k = 0 := h i h₁
  clear h
  fin_cases s
  · exact first _ _
  · exact second _ _
  · have p := atLast 3 (by decide)
    simp [basis,Fin.sum_univ_four] at p
    have q := eq_neg_of_add_eq_zero_left p
    rw [chart];simp [table,common,q,phaseNeg];ring
  · have p := atLast 3 (by decide)
    simp [basis,Fin.sum_univ_four] at p
    have q := eq_of_sub_eq_zero (show x 2-x 1 = 0 by rw [sub_eq_add_neg,add_comm];exact p)
    rw [chart];simp [table,common,q]
  · have p := atLast 3 (by decide)
    simp [basis,Fin.sum_univ_four,←sub_eq_add_neg] at p
    rw [chart];simp [table,common,eq_of_sub_eq_zero p];ring
  · have p := atLast 3 (by decide)
    simp [basis,Fin.sum_univ_four,←sub_eq_add_neg] at p
    rw [chart];simp [table,common,eq_of_sub_eq_zero p]
  · have p := atLast 2 (by decide)
    have q := atLast 3 (by decide)
    simp [basis,Fin.sum_univ_four,←sub_eq_add_neg] at p q
    rw [chart]
    simp [table,common,eq_of_sub_eq_zero q,eq_neg_of_add_eq_zero_left p,phaseNeg]

  have p := atLast 2 (by decide)
  have q := atLast 3 (by decide)
  simp [basis,Fin.sum_univ_four,←sub_eq_add_neg] at p q
  have d := eq_of_sub_eq_zero (show x 2-x 1 = 0 by rw [sub_eq_add_neg,add_comm];exact p)
  rw [chart]
  simp [table,common,eq_of_sub_eq_zero q,d]


end
end KSVeil