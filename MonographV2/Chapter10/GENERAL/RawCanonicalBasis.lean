import ExcludedSheetConsumer
import RecursiveFlagPivot
open Set Polynomial SignBudget
namespace MF01.General
noncomputable section

/-- Canonical pivot reduction of an arbitrary ordered monic register sequence.
The raw normalization supplies the precise degree and leading coefficient. -/
def canonicalizeRegisters (B : ℕ→Poly) : (j:ℕ)→Poly
  | j => B j - C ((B j).coeff 0) -
      ∑ i : Fin j, C ((B j).coeff (2^i.val)) * canonicalizeRegisters B i
termination_by j => j
decreasing_by omega

theorem canonicalizeRegisters_degree (B:ℕ→Poly)
    (hd:∀ j,(B j).natDegree=2^j) (hm:∀j,(B j).Monic) (j:ℕ) :
    (canonicalizeRegisters B j).natDegree=2^j ∧ (canonicalizeRegisters B j).Monic := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    let R := ∑ i:Fin j,C ((B j).coeff (2^i.val))*canonicalizeRegisters B i
    have hR : R.natDegree<2^j := by
      cases j with
      | zero => simp [R]
      | succ j =>
        apply lt_of_le_of_lt (weighted_degree _ _ (B:=2^j) ?_)
        · exact Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
        · intro i
          rw [(ih i i.isLt).1]
          exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    have hc : (C ((B j).coeff 0)).natDegree<(B j).natDegree := by rw [hd]; simp
    have h₁ : (B j-C ((B j).coeff 0)).natDegree=2^j :=
      (natDegree_sub_eq_left_of_natDegree_lt hc).trans (hd j)
    have h₂ : (B j-C ((B j).coeff 0)).Monic := (hm j).sub_of_left (degree_lt_degree hc)
    have h₃ : R.natDegree<(B j-C ((B j).coeff 0)).natDegree := by rw [h₁]; exact hR
    rw [canonicalizeRegisters]
    change (B j-C ((B j).coeff 0)-R).natDegree=2^j ∧ (B j-C ((B j).coeff 0)-R).Monic
    exact ⟨(natDegree_sub_eq_left_of_natDegree_lt h₃).trans h₁,h₂.sub_of_left (degree_lt_degree h₃)⟩

theorem canonicalizeRegisters_constant (B : ℕ→Poly) (j:ℕ) :
    (canonicalizeRegisters B j).coeff 0=0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [canonicalizeRegisters]
    simp only [coeff_sub,coeff_C_zero,sub_self,finsetSum_coeff,coeff_C_mul]
    have hs : (∑ i:Fin j,(B j).coeff (2^i.val)*(canonicalizeRegisters B i).coeff 0)=0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [ih i i.isLt,mul_zero]
    rw [hs,sub_zero]

theorem canonicalizeRegisters_pivot (B:ℕ→Poly)
    (hd:∀ j,(B j).natDegree=2^j) (hm:∀ j,(B j).Monic) (j l:ℕ) :
    (canonicalizeRegisters B j).coeff (2^l) = if l=j then 1 else 0 := by
  induction j using Nat.strong_induction_on generalizing l with
  | ind j ih =>
    by_cases he:l=j
    · subst l
      have H := canonicalizeRegisters_degree B hd hm j
      rw [← H.1,H.2.coeff_natDegree]
      simp
    · simp only [he,ite_false]
      by_cases hlt:l<j
      · rw [canonicalizeRegisters]
        have hc : (C ((B j).coeff 0)).coeff (2^l)=0 := by simp [coeff_C]
        simp only [coeff_sub,hc,sub_zero,finsetSum_coeff,coeff_C_mul]
        let q : Fin j := ⟨l,hlt⟩
        rw [Finset.sum_eq_single q]
        · rw [ih q q.isLt]
          simp [q]
        · intro i _ hi
          rw [ih i i.isLt]
          have hne : l≠i.val := fun h => hi (Fin.ext h.symm)
          simp [hne]
        · simp
      · have H := canonicalizeRegisters_degree B hd hm j
        apply coeff_eq_zero_of_natDegree_lt
        rw [H.1]
        exact Nat.pow_lt_pow_right (by decide : 1<2) (by omega)

/-- Every canonical register differs from its original by the exact earlier
canonical register combination. -/
theorem register_reconstruction (B:ℕ→Poly) (j:ℕ) :
    B j = canonicalizeRegisters B j + C ((B j).coeff 0) +
      ∑ i:Fin j,C ((B j).coeff (2^i.val))*canonicalizeRegisters B i := by
  conv_rhs => lhs; lhs; rw [canonicalizeRegisters]
  ring

end
end MF01.General
