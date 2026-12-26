import RecursiveFlagDegree
namespace MF01.General
open Polynomial
noncomputable section

theorem canonicalFlag_constant (u d : ℕ→ℕ→ℝ) (j:ℕ) :
    (canonicalFlag u d j).coeff 0 = 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _|_|_|j
    · simp [canonicalFlag]
    · simp [canonicalFlag,coeff_X_pow]
    · simp [canonicalFlag,coeff_X_pow]
    · let V := canonicalFlag u d (j+2)
      let U := ∑ i : Fin (j+2), C (u (j+3) i)*canonicalFlag u d i
      let D := ∑ i : Fin (j+2), C (d (j+3) i)*canonicalFlag u d i
      let W := (V+U)^2-D^2
      simp only [canonicalFlag]
      change (W-C (W.coeff 0) - ∑ i:Fin (j+3), C (W.coeff (2^i.val))*canonicalFlag u d i).coeff 0=0
      simp only [coeff_sub,coeff_C_zero,sub_self,finsetSum_coeff,coeff_C_mul]
      have hsum : (∑ i:Fin (j+3),W.coeff (2^i.val)*(canonicalFlag u d i).coeff 0)=0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [ih i (by omega),mul_zero]
      rw [hsum,sub_zero]

theorem canonicalFlag_pivot (u d : ℕ→ℕ→ℝ) (j:ℕ) :
    ∀ l≤j, (canonicalFlag u d j).coeff (2^l)=if l=j then 1 else 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro l hl
    by_cases he:l=j
    · subst l
      have H := canonicalFlag_degree_monic u d j
      rw [← H.1,H.2.coeff_natDegree]
      simp
    · have hlt : l<j := lt_of_le_of_ne hl he
      simp only [he,ite_false]
      rcases j with _|_|_|j
      · omega
      · have hl0:l=0 := by omega
        subst l
        simp [canonicalFlag,coeff_X_pow]
      · interval_cases l <;> simp [canonicalFlag,coeff_X_pow]
      · let V := canonicalFlag u d (j+2)
        let U := ∑ i : Fin (j+2), C (u (j+3) i)*canonicalFlag u d i
        let D := ∑ i : Fin (j+2), C (d (j+3) i)*canonicalFlag u d i
        let W := (V+U)^2-D^2
        simp only [canonicalFlag]
        change (W-C (W.coeff 0) - ∑ i:Fin (j+3), C (W.coeff (2^i.val))*canonicalFlag u d i).coeff (2^l)=0
        have hc : (C (W.coeff 0)).coeff (2^l)=0 := by
          simp [coeff_C]
        simp only [coeff_sub,hc,sub_zero,finsetSum_coeff,coeff_C_mul]
        let q : Fin (j+3) := ⟨l,by omega⟩
        rw [Finset.sum_eq_single q]
        · have hq : (canonicalFlag u d q).coeff (2^l)=1 := by
            have H := canonicalFlag_degree_monic u d l
            change (canonicalFlag u d l).coeff (2^l)=1
            rw [← H.1,H.2.coeff_natDegree]
          simp [q,hq]
        · intro i _ hi
          have hne : i.val≠l := fun E => hi (Fin.ext E)
          by_cases hli : l ≤ i.val
          · rw [ih i (by omega) l hli]
            simp [Ne.symm hne]
          · have H := canonicalFlag_degree_monic u d i
            have hp : (2:ℕ)^i.val < 2^l := Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
            have hz : (canonicalFlag u d i).coeff (2^l)=0 := coeff_eq_zero_of_natDegree_lt (by rw [H.1]; exact hp)
            rw [hz,mul_zero]
        · simp

#print axioms canonicalFlag_constant
#print axioms canonicalFlag_pivot
end
end MF01.General
