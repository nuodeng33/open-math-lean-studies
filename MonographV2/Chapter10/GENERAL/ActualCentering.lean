import ActualFormulaThree
import Mathlib.Algebra.Polynomial.Taylor
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

lemma translated_penultimate (p:Poly) (n:ℕ) (hp:p.natDegree=n+1) (a:ℝ) :
    (p.comp (X+C a)).coeff n=p.coeff n+(n+1:ℕ)*p.coeff (n+1)*a := by
  rw [←taylor_apply,taylor_coeff]
  have hdeg : (hasseDeriv n p).natDegree≤1 := by
    apply (natDegree_hasseDeriv_le p n).trans
    rw [hp]; omega
  have he : hasseDeriv n p=C (p.coeff n)+C ((n+1:ℕ)*p.coeff (n+1))*X := by
    ext k
    by_cases hk:k>1
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk),coeff_add,coeff_C,coeff_C_mul,coeff_X]
      simp [show k≠0 by omega,show k≠1 by omega]
    · interval_cases k
      · simp [hasseDeriv_coeff]
      · simp [hasseDeriv_coeff,Nat.add_comm 1 n,Nat.choose_succ_self_right]
  rw [he]
  simp

lemma lower_lt_penultimate {i j:ℕ} (hi:i<j) (hj:2≤j) : 2^i < 2^j-1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have h1 : 2^i≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2≤2^k := by
    simpa using (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤k))
  rw [pow_succ]
  omega

lemma actualCanonical_penultimate {m:ℕ} (z:NormalizedSource m) (a:ℝ) {j:ℕ} (hj:2≤j) :
    (actualCanonical z a j).coeff (2^j-1)=(rawRegister z a j).coeff (2^j-1) := by
  unfold actualCanonical
  rw [canonicalizeRegisters]
  have hn : 2^j-1≠0 := by
    have h : 2≤2^j := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤j))
    omega
  simp only [coeff_sub,coeff_C,hn,ite_false,sub_zero,finsetSum_coeff,coeff_C_mul]
  have hs : (∑ i:Fin j,(rawRegister z a j).coeff (2^i.val)*(actualCanonical z a i).coeff (2^j-1))=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hz : (actualCanonical z a i).coeff (2^j-1)=0 := coeff_eq_zero_of_natDegree_lt (by rw [(actualCanonical_degree_monic z a i).1]; exact lower_lt_penultimate i.isLt hj)
    rw [hz,mul_zero]
  rw [hs,sub_zero]

lemma shiftedOperand_degree_monic {m:ℕ} (z:NormalizedSource m) (a:ℝ) {j b:ℕ}
    (hj:j<m) (hb:b<2) :
    (shiftedLine z a j (2*j+b)).natDegree=2^j ∧ (shiftedLine z a j (2*j+b)).Monic := by
  have htop := shiftedOperand_top z a hj hb
  have hcap : (shiftedLine z a j (2*j+b)).natDegree≤2^j := by
    unfold shiftedLine
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
    exact line_degree_cap j _ _ _ (wire_degree_caps _ j).1
  have hd := le_antisymm hcap (le_natDegree_of_ne_zero (by rw [htop]; norm_num))
  exact ⟨hd,by rw [Monic,leadingCoeff,hd,htop]⟩

lemma shiftedOperand_penultimate {m:ℕ} (z:NormalizedSource m) (a:ℝ) {j b:ℕ}
    (hj:j<m) (hb:b<2) (h2:2≤j) :
    (shiftedLine z a j (2*j+b)).coeff (2^j-1)=(rawRegister z a j).coeff (2^j-1) := by
  conv_lhs => rw [shiftedOperand_expand z a hj hb]
  have hn : 2^j-1≠0 := by
    have h : 2≤2^j := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤j))
    omega
  simp only [coeff_add,coeff_C,hn,ite_false,add_zero,finsetSum_coeff,coeff_C_mul]
  have hs : (∑ i:Fin j,(shiftedLine z a j (2*j+b)).coeff (2^i.val)*(actualCanonical z a i).coeff (2^j-1))=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hz : (actualCanonical z a i).coeff (2^j-1)=0 := coeff_eq_zero_of_natDegree_lt (by rw [(actualCanonical_degree_monic z a i).1]; exact lower_lt_penultimate i.isLt h2)
    rw [hz,mul_zero]
  rw [hs,add_zero,actualCanonical_penultimate z a h2]

theorem rawRegister_penultimate_succ {m:ℕ} (z:NormalizedSource m) (a:ℝ) {j:ℕ}
    (hj:j<m) (h2:2≤j) :
    (rawRegister z a (j+1)).coeff (2^(j+1)-1)=2*(rawRegister z a j).coeff (2^j-1) := by
  have hP := shiftedOperand_degree_monic z a hj (b:=0) (by decide)
  simp only [add_zero] at hP
  have hQ := shiftedOperand_degree_monic z a hj (b:=1) (by decide)
  have H := hP.2.nextCoeff_mul hQ.2
  have H' : (rawRegister z a (j+1)).nextCoeff=(shiftedLine z a j (2*j)).nextCoeff+
    (shiftedLine z a j (2*j+1)).nextCoeff := by
    rw [rawRegister_succ_product z a hj]
    simpa using H
  have hp : 0<(2:ℕ)^j := Nat.two_pow_pos _
  have hdp := (rawRegister_degree_monic z a (j+1)).1
  rw [nextCoeff_of_natDegree_pos (by rw [hdp]; exact Nat.two_pow_pos _),hdp] at H'
  rw [nextCoeff_of_natDegree_pos (by rw [hP.1]; exact hp),hP.1,
    nextCoeff_of_natDegree_pos (by rw [hQ.1]; exact hp),hQ.1] at H'
  rw [show (shiftedLine z a j (2*j)).coeff (2^j-1)=(rawRegister z a j).coeff (2^j-1) by
    simpa using shiftedOperand_penultimate z a hj (b:=0) (by decide) h2,
    shiftedOperand_penultimate z a hj (b:=1) (by decide) h2] at H'
  linarith

lemma rawRegister_penultimate_back {m:ℕ} (z:NormalizedSource m) (a:ℝ) {j k:ℕ}
    (h2:2≤j) (hjk:j≤k) (hkm:k≤m)
    (hz:(rawRegister z a k).coeff (2^k-1)=0) :
    (rawRegister z a j).coeff (2^j-1)=0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he:j=k+1
    · simpa [he] using hz
    · apply ih (by omega) (by omega)
      rw [rawRegister_penultimate_succ z a (by omega) (by omega)] at hz
      linarith

end
end MF01.General
