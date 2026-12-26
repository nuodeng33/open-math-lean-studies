import TriangularRowInverse
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

theorem shiftedLine_evalRegisterRow {m:ℕ} (z:NormalizedSource m) (a:ℝ) {j:ℕ} (hj:j≤m) (r:ℕ) :
    shiftedLine z a j r =
      evalRegisterRow (rawRegister z a) (j+1) (slots m z.val r) := by
  unfold shiftedLine line evalRegisterRow
  rw [sum_comp,show j+2=j+1+1 by omega,Finset.sum_range_succ']
  simp only [weights,row]
  rw [C_mul_comp,wire_const,one_comp,mul_one,add_comm]
  congr 1
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [C_mul_comp,wire_predecessor _ _ _ (by have := i.isLt; omega)]
  simp [rawRegister,show i.val≤m by have := i.isLt; omega]

/-- Actual normalized rows are recovered uniquely from their centered
polynomial operand or readout, with no assumptions beyond full degree.
All unused padding indices remain separate and are not constrained. -/
theorem shiftedLine_decode {m:ℕ} (z:NormalizedSource m) (a:ℝ) {j:ℕ} (hj:j≤m) (r i:ℕ) (hi:i≤j+1) :
    decodeRow (rawRegister z a) (j+1) (shiftedLine z a j r) i=slots m z.val r i := by
  rw [shiftedLine_evalRegisterRow z a hj]
  exact decodeRow_eval (fun k=>(rawRegister_degree_monic z a k).1)
    (fun k=>(rawRegister_degree_monic z a k).2) _ _ _ hi

variable {P₀:Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]

theorem decodeRow_smooth (B:P₀→ℕ→Poly) (W:P₀→Poly)
    (hB:∀ j,CoeffSmooth (fun p=>B p j)) (hW:CoeffSmooth W) (n i:ℕ) :
    ContDiff ℝ 1 (fun p=>decodeRow (B p) n (W p) i) := by
  induction n generalizing W with
  | zero =>
    simp only [decodeRow]
    split
    · exact hW 0
    · exact contDiff_const
  | succ n ih =>
    simp only [decodeRow]
    split
    · exact hW (2^n)
    · exact ih _ (coeffSmooth_sub hW (coeffSmooth_mul (coeffSmooth_C (hW (2^n))) (hB n)))

end
end MF01.General
