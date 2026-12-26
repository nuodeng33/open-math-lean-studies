import OperandSwap
open Set Filter Topology Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
open scoped BigOperators
namespace MF01.General
noncomputable section

def rawDifference (m : ℕ) (z : NormalizedSource m) (j : ℕ) : Poly :=
  C (1/2 : ℝ) *
    (line j (wire X (weights (slots m z.val)) j) (weights (slots m z.val) (2*j)) -
     line j (wire X (weights (slots m z.val)) j) (weights (slots m z.val) (2*j+1)))

lemma rawDifference_reduce {m j : ℕ} (hj : j+1<m) (z : NormalizedSource m) :
    rawDifference m z (j+1) =
    C (1/2 : ℝ) * line j (wire X (weights (slots m z.val)) j)
      (row (fun i => slots m z.val (2*(j+1)) i-slots m z.val (2*(j+1)+1) i)) := by
  let c := slots m z.val
  unfold rawDifference
  congr 1
  unfold line
  simp only [weights,show j+1+2 = j+2+1 by omega]
  rw [Finset.sum_range_succ _ (j+2),Finset.sum_range_succ _ (j+2)]
  have h0 := normalized_pivots z hj (b:=0) (by decide)
  have h1 := normalized_pivots z hj (b:=1) (by decide)
  simp only [add_zero] at h0
  -- The top term cancels; older registers are identical to the preceding step.
  rw [show row (c (2*(j+1))) (j+2) = 1 by rw [row]; exact congrArg C h0,
      show row (c (2*(j+1)+1)) (j+2) = 1 by rw [row]; exact congrArg C h1]
  simp only [one_mul,add_sub_add_right_eq_sub]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hn : i≠j+2 := ne_of_lt (Finset.mem_range.mp hi)
  simp only [wire,hn,ite_false,row,map_sub]
  ring

theorem rawDifference_cap {m j : ℕ} (hj : j+1<m) (z : NormalizedSource m) :
    (rawDifference m z (j+1)).natDegree ≤ 2^j := by
  rw [rawDifference_reduce hj]
  exact (natDegree_C_mul_le _ _).trans (line_degree_cap j _ _ _ (wire_degree_caps _ j).1)

theorem rawDifference_coeff {m j : ℕ} (hj : j+1<m) (z : NormalizedSource m) :
    (rawDifference m z (j+1)).coeff (2^j) = eRaw m z.val (j+1) := by
  rw [rawDifference_reduce hj,coeff_C_mul,line_top,normalized_topWire z j (by omega)]
  unfold eRaw
  ring

/-- Translation does not alter the highest difference coordinate. -/
theorem translated_difference_coeff {m j : ℕ} (hj : j+1<m) (z : NormalizedSource m) (a : ℝ) :
    ((rawDifference m z (j+1)).comp (X + C a)).coeff (2^j) = eRaw m z.val (j+1) := by
  rw [←rawDifference_coeff hj z]
  let p := rawDifference m z (j+1)
  have hb : p.natDegree ≤ 2^j := rawDifference_cap hj z
  have hc : (p.comp (X+C a)).natDegree = p.natDegree := by rw [natDegree_comp,natDegree_X_add_C,mul_one]
  change (p.comp (X+C a)).coeff (2^j) = p.coeff (2^j)
  by_cases he : p.natDegree=2^j
  · rw [← he,← hc,coeff_natDegree,hc,coeff_natDegree]
    simp [leadingCoeff_comp (by simp : (X+C a : Poly).natDegree ≠ 0)]
  · have ht := lt_of_le_of_ne hb he
    rw [coeff_eq_zero_of_natDegree_lt (hc ▸ ht),coeff_eq_zero_of_natDegree_lt ht]

end
end MF01.General
