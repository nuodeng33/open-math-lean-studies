import CenteredCompiler
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

def centerExtract {m:ℕ} (z:NormalizedSource m) : CenteredData where
  a := actualCenter z
  b := (shiftedLine z (actualCenter z) 1 2).coeff 1
  lambda := normalizedLambda z
  c := fun r => (shiftedLine z (actualCenter z) (r/2) r).coeff 0
  u := actualUcoeff z
  d := actualDcoeff z
  read := fun i => if i=0 then (shiftedLine z (actualCenter z) m (2*m)).coeff 0
    else (shiftedLine z (actualCenter z) m (2*m)).coeff (2^(i-1))
  pad := slots m z.val

lemma centerExtract_N {m:ℕ} (z:NormalizedSource m) (hm:2≤m) {j:ℕ} (hj:j≤m) :
    (centerExtract z).N j=actualCanonical z (actualCenter z) j :=
  (actualCanonical_eq_flag z hm j hj).symm

lemma centerExtract_U {m:ℕ} (z:NormalizedSource m) (hm:2≤m) {j:ℕ} (hj:j<m) (h2:2≤j) :
    (centerExtract z).U j=extractedU z (actualCenter z) j := by
  rw [CenteredData.U,ite_eq_right (by omega),extractedU_expand z _ hj]
  apply Finset.sum_congr rfl
  intro i _
  rw [centerExtract_N z hm (by have := i.isLt; omega)]
  rfl

lemma centerExtract_D {m:ℕ} (z:NormalizedSource m) (hm:2≤m) {j:ℕ} (hj:j<m) (h2:2≤j) :
    (centerExtract z).D j=extractedD z (actualCenter z) j := by
  rw [CenteredData.D,ite_eq_right (by omega),ite_eq_right (by omega),extractedD_expand z _ hj]
  apply Finset.sum_congr rfl
  intro i _
  rw [centerExtract_N z hm (by have := i.isLt; omega)]
  rfl

lemma centeredOperand_plus {m:ℕ} (z:NormalizedSource m) (a:ℝ) (j:ℕ) :
    actualCanonical z a j+extractedU z a j+extractedD z a j=centeredOperand z a j 0 := by
  unfold extractedU extractedD
  calc
    _ = C (1/2:ℝ)*2*centeredOperand z a j 0 := by ring
    _ = _ := by rw [halfC_two,one_mul]

lemma centeredOperand_minus {m:ℕ} (z:NormalizedSource m) (a:ℝ) (j:ℕ) :
    actualCanonical z a j+extractedU z a j-extractedD z a j=centeredOperand z a j 1 := by
  unfold extractedU extractedD
  calc
    _ = C (1/2:ℝ)*2*centeredOperand z a j 1 := by ring
    _ = _ := by rw [halfC_two,one_mul]

lemma actual_second_linear_opposite {m:ℕ} (z:NormalizedSource m) (hm:2≤m) :
    (shiftedLine z (actualCenter z) 1 2).coeff 1+
      (shiftedLine z (actualCenter z) 1 3).coeff 1=0 := by
  have hP := shiftedOperand_degree_monic z (actualCenter z) (j:=1) (b:=0) (by omega) (by decide)
  have hQ := shiftedOperand_degree_monic z (actualCenter z) (j:=1) (b:=1) (by omega) (by decide)
  have H := hP.2.nextCoeff_mul hQ.2
  have hreg := rawRegister_succ_product z (actualCenter z) (j:=1) (by omega)
  change rawRegister z (actualCenter z) 2 =
    shiftedLine z (actualCenter z) 1 2*shiftedLine z (actualCenter z) 1 3 at hreg
  change (shiftedLine z (actualCenter z) 1 2*shiftedLine z (actualCenter z) 1 3).nextCoeff =
    (shiftedLine z (actualCenter z) 1 2).nextCoeff+(shiftedLine z (actualCenter z) 1 3).nextCoeff at H
  rw [←hreg] at H
  have hd := (rawRegister_degree_monic z (actualCenter z) 2).1
  change (rawRegister z (actualCenter z) 2).natDegree=4 at hd
  have hP' : (shiftedLine z (actualCenter z) 1 2).natDegree=2 := hP.1
  have hQ' : (shiftedLine z (actualCenter z) 1 3).natDegree=2 := hQ.1
  rw [nextCoeff_of_natDegree_pos (by rw [hd]; decide),hd,
    nextCoeff_of_natDegree_pos (by rw [hP']; decide),hP',
    nextCoeff_of_natDegree_pos (by rw [hQ']; decide),hQ'] at H
  have hz := actualCentered_penultimate_zero z (j:=2) le_rfl hm
  rw [actualCanonical_penultimate z _ le_rfl] at hz
  exact H.symm.trans hz

theorem centerExtract_operand {m:ℕ} (z:NormalizedSource m) (hm:2≤m) {j b:ℕ}
    (hj:j<m) (hb:b<2) :
    (centerExtract z).operand j b=shiftedLine z (actualCenter z) j (2*j+b) := by
  have hc : (centerExtract z).c (2*j+b)=(shiftedLine z (actualCenter z) j (2*j+b)).coeff 0 := by
    simp [centerExtract,show (2*j+b)/2=j by omega]
  unfold CenteredData.operand
  rw [hc,centerExtract_N z hm hj.le]
  by_cases h2:2≤j
  · rw [centerExtract_U z hm hj h2,centerExtract_D z hm hj h2]
    have h : b=0∨b=1 := by omega
    rcases h with rfl|rfl
    · simp only [ite_true,add_zero]
      rw [centeredOperand_plus]
      unfold centeredOperand
      simp
    · simp only [Nat.one_ne_zero,ite_false,←sub_eq_add_neg]
      rw [centeredOperand_minus]
      unfold centeredOperand
      simp
  · have hj0:j=0∨j=1 := by omega
    rcases hj0 with rfl|rfl
    · simp [CenteredData.U,CenteredData.D,actualCanonical_zero]
      have h := shiftedOperand_expand z (actualCenter z) hj hb
      simpa [actualCanonical_zero,add_comm] using h.symm
    · have h := shiftedOperand_expand z (actualCenter z) hj hb
      have hsum := actual_second_linear_opposite z hm
      have hb':b=0∨b=1 := by omega
      rcases hb' with rfl|rfl
      · simp [CenteredData.U,CenteredData.D,centerExtract,actualCanonical_one]
        simpa [actualCanonical_one,actualCanonical_zero,Fin.sum_univ_one,add_comm,add_left_comm,add_assoc] using h.symm
      · have hn : (shiftedLine z (actualCenter z) 1 3).coeff 1=
          -(shiftedLine z (actualCenter z) 1 2).coeff 1 := by linarith
        simp [CenteredData.U,CenteredData.D,centerExtract,actualCanonical_one]
        rw [h]
        simp [actualCanonical_one,actualCanonical_zero,hn,map_neg]
        ring

theorem centerExtract_output {m:ℕ} (z:NormalizedSource m) (hm:2≤m) :
    (centerExtract z).output m = shiftedLine z (actualCenter z) m (2*m) := by
  unfold CenteredData.output
  rw [centerExtract_N z hm le_rfl]
  change C (normalizedLambda z)*actualCanonical z (actualCenter z) m+C _+_ = _
  conv_rhs => rw [shiftedLine_expand z (actualCenter z) le_rfl (2*m)]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,shiftedReadout_top]
  have hsum : (∑ i:Fin m,C ((centerExtract z).read (i.val+1))* (centerExtract z).N i)=
    ∑ i:Fin m,C ((shiftedLine z (actualCenter z) m (2*m)).coeff (2^i.val))*actualCanonical z (actualCenter z) i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [centerExtract_N z hm (by have := i.isLt; omega)]
    simp [centerExtract]
  rw [hsum]
  simp [centerExtract]
  abel

end
end MF01.General
