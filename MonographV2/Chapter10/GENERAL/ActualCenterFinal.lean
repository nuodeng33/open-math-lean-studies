import ActualCentering
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

def normalizedLambda {m:ℕ} (z:NormalizedSource m) : ℝ := (rawPoly m z.val).coeff (2^m)

lemma normalizedLambda_nonzero {m:ℕ} (z:NormalizedSource m) :
    normalizedLambda z≠0 := z.property.1

def actualCenter {m:ℕ} (z:NormalizedSource m) : ℝ :=
  (rawPoly m z.val).coeff (2^m-1)/((2^m:ℕ)*normalizedLambda z)

lemma normalizedPoly_degree {m:ℕ} (z:NormalizedSource m) :
    (rawPoly m z.val).natDegree=2^m := by
  unfold rawPoly readout
  exact le_antisymm (line_degree_cap m _ _ _ (wire_degree_caps _ m).1)
    (le_natDegree_of_ne_zero (normalizedLambda_nonzero z))

lemma actualCenter_penultimate_zero {m:ℕ} (z:NormalizedSource m) :
    ((rawPoly m z.val).comp (X+C (-actualCenter z))).coeff (2^m-1)=0 := by
  have hn : 2^m-1+1=2^m := by have := Nat.two_pow_pos m; omega
  rw [translated_penultimate _ _ (by rw [hn]; exact normalizedPoly_degree z),hn]
  change _+_ * normalizedLambda z * (-actualCenter z)=0
  unfold actualCenter
  have hd : (((2^m:ℕ):ℝ)*normalizedLambda z)≠0 := mul_ne_zero
    (by exact_mod_cast (Nat.two_pow_pos m).ne') (normalizedLambda_nonzero z)
  field_simp [normalizedLambda_nonzero z,hd]
  ring

lemma shiftedReadout_top {m:ℕ} (z:NormalizedSource m) (a:ℝ) :
    (shiftedLine z a m (2*m)).coeff (2^m)=normalizedLambda z := by
  change ((rawPoly m z.val).comp (X+C (-a))).coeff (2^m)=_
  rw [shifted_topCoeff _ _ (normalizedPoly_degree z).le]
  rfl

lemma shiftedReadout_penultimate {m:ℕ} (z:NormalizedSource m) (a:ℝ) (hm:2≤m) :
    (shiftedLine z a m (2*m)).coeff (2^m-1)=normalizedLambda z*(rawRegister z a m).coeff (2^m-1) := by
  conv_lhs => rw [shiftedLine_expand z a le_rfl (2*m)]
  have hn : 2^m-1≠0 := by
    have h : 2≤2^m := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤m))
    omega
  rw [Fin.sum_univ_castSucc]
  simp only [coeff_add,coeff_C,hn,ite_false,zero_add,finsetSum_coeff,coeff_C_mul,Fin.val_castSucc,Fin.val_last]
  have hs : (∑ i:Fin m,(shiftedLine z a m (2*m)).coeff (2^i.val)*(actualCanonical z a i).coeff (2^m-1))=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hz : (actualCanonical z a i).coeff (2^m-1)=0 := coeff_eq_zero_of_natDegree_lt
      (by rw [(actualCanonical_degree_monic z a i).1]; exact lower_lt_penultimate i.isLt hm)
    rw [hz,mul_zero]
  rw [hs,zero_add,shiftedReadout_top,actualCanonical_penultimate z a hm]

theorem actualCentered_penultimate_zero {m:ℕ} (z:NormalizedSource m) {j:ℕ}
    (hj:2≤j) (hjm:j≤m) :
    (actualCanonical z (actualCenter z) j).coeff (2^j-1)=0 := by
  rw [actualCanonical_penultimate z _ hj]
  apply rawRegister_penultimate_back z _ hj hjm le_rfl
  have h := shiftedReadout_penultimate z (actualCenter z) (hj.trans hjm)
  change ((rawPoly m z.val).comp (X+C (-actualCenter z))).coeff (2^m-1)=_ at h
  rw [actualCenter_penultimate_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (normalizedLambda_nonzero z)

theorem actualCanonical_two {m:ℕ} (z:NormalizedSource m) (hm:2≤m) :
    actualCanonical z (actualCenter z) 2=X^4 := by
  let N := actualCanonical z (actualCenter z) 2
  have hd : N.natDegree=4 := (actualCanonical_degree_monic z _ 2).1
  have hmon := (actualCanonical_degree_monic z (actualCenter z) 2).2
  have h0 := actualCanonical_constant z (actualCenter z) 2
  have h1 := actualCanonical_pivot z (actualCenter z) 2 0
  have h2 := actualCanonical_pivot z (actualCenter z) 2 1
  have h3 := actualCentered_penultimate_zero z (j:=2) le_rfl hm
  change N=X^4
  ext n
  by_cases hn:n>4
  · simp [coeff_eq_zero_of_natDegree_lt (hd.symm ▸ hn),coeff_X_pow,show n≠4 by omega]
  · interval_cases n
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · rw [←hd,hmon.coeff_natDegree]
      simp [coeff_X_pow,hd]

end
end MF01.General
