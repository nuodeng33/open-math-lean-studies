module

public import PairLaurent.Expressions
public import PairBReal.Main
public import PairCReal.Main

/-! PAIR-CHARTS. The exact Laurent residue of the B head and its additive row-fifteen correction. -/
@[expose] public section
namespace MultiplicationBudget.PairLaurent
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open MeanPair PairPrefix

variable {u v : PS} {m n : ℕ} {G D P : ℝ[X]}

lemma centered {n : ℕ} (h : Head n P) : Centered n P :=
  ⟨⟨h.degree.le,h.top⟩,h.center⟩

lemma head_B (G D : ℝ[X]) : PairBReal.HeadOK G D ↔ errorB G D = 0 := by
  rw [PairBReal.HeadOK,neg_mul,errorB,add_eq_zero_iff_eq_neg]
  rfl

lemma head_C (P D : ℝ[X]) : PairCReal.HeadOK P D ↔ errorC P D = 0 := by
  rw [PairCReal.HeadOK,neg_mul,errorC,add_eq_zero_iff_eq_neg]
  rfl

lemma corrected_head (hg : Head 20 G) (D : ℝ[X]) : Head 20 (corrected G D) := by
  exact hg.add (by have := natDegree_C_mul_le (errorB G D) (X^15);rw [natDegree_X_pow] at this;omega)

lemma correction (G D : ℝ[X]) (a : ℝ) :
    errorB (G+C a*X^15) D = errorB G D - a := by
  norm_num [errorB,drop5,coeff_X_pow]
  ring

lemma corrected_passes (G D : ℝ[X]) : PairBReal.HeadOK (corrected G D) D := by
  rw [head_B,corrected,correction,sub_self]

end
end MultiplicationBudget.PairLaurent
