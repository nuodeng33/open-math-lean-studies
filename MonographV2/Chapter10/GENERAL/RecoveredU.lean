import RecoverFlags
namespace MF01.General
open Polynomial
noncomputable section

theorem squareRootSteps_cap (F:P) (n m:ℕ) (hm:m≤n) (Q:P)
    (hd:Q.natDegree≤n) (hc:Q.coeff n=1) :
    (squareRootSteps F n m Q).natDegree≤n ∧ (squareRootSteps F n m Q).coeff n=1 := by
  induction m generalizing Q with
  | zero => exact ⟨hd,hc⟩
  | succ m ih =>
    rw [squareRootSteps]
    dsimp only
    apply ih (by omega)
    · exact (natDegree_add_le _ _).trans (max_le hd ((natDegree_monomial_le _).trans (by omega)))
    · rw [coeff_add,coeff_monomial]
      simp [show m≠n by omega,hc]

theorem squareRootRec_degree_monic (F:P) (n:ℕ) :
    (squareRootRec F n).natDegree=n ∧ (squareRootRec F n).Monic := by
  have H : (squareRootRec F n).natDegree≤n ∧ (squareRootRec F n).coeff n=1 := squareRootSteps_cap F n n le_rfl (X^n) (by simp) (by simp [coeff_X_pow])
  have hd : (squareRootRec F n).natDegree=n :=
    natDegree_eq_of_le_of_coeff_ne_zero H.1 (by rw [H.2]; norm_num)
  exact ⟨hd,by rw [Monic,← coeff_natDegree,hd,H.2]⟩

theorem canonicalSpace_constCoeff (u d:ℕ→ℕ→ℝ) (j:ℕ) (a:Fin (j+1)→ℝ) :
    (∑ i,C (a i)*canonicalFlag u d i).coeff 0=0 := by
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_C_mul,canonicalFlag_constant,mul_zero]

theorem gateU_const (u d:ℕ→ℕ→ℝ) (j:ℕ) : (gateU u d j).coeff 0=0 :=
  canonicalSpace_constCoeff u d (j+1) _

theorem gateD_const (u d:ℕ→ℕ→ℝ) (j:ℕ) : (gateD u d j).coeff 0=0 :=
  canonicalSpace_constCoeff u d (j+1) _

/-- The descending root determines the actual U_j, not merely some
element of the earlier span: the only undetermined term is its constant. -/
theorem canonical_descent_U (u d:ℕ→ℕ→ℝ) (j:ℕ) (F L:P)
    (hF:F=canonicalFlag u d (j+3)+L) (hL:L∈canonicalSpace u d (j+2)) :
    let Q := squareRootRec F (2^(j+2))
    Q-C (Q.coeff 0)-canonicalFlag u d (j+2) = gateU u d j := by
  dsimp only
  let V := canonicalFlag u d (j+2)
  let U := gateU u d j
  let D := gateD u d j
  let M := V+U
  let Q := squareRootRec F (2^(j+2))
  let W := M^2-D^2
  have H := canonical_descent_step u d j F L hF hL
  have hE : F-M^2+D^2∈canonicalSpace u d (j+2) := by
    have he : F-M^2+D^2=L-(W-canonicalFlag u d (j+3)) := by unfold W; rw [hF]; ring
    rw [he]
    exact canonicalSpace_sub hL (canonicalFlag_difference u d j)
  have hSQ : Q^2-M^2∈canonicalSpace u d (j+2) := by
    have he : Q^2-M^2=(F-M^2+D^2)-(F-Q^2+D^2) := by ring
    rw [he]
    exact canonicalSpace_sub hE H.2.2
  have hQ : Q.natDegree=2^(j+2) ∧ Q.Monic := squareRootRec_degree_monic F (2^(j+2))
  have hV := canonicalFlag_degree_monic u d (j+2)
  have hU := canonicalSpace_degree (gateU_mem u d j)
  have hlt : U.natDegree<V.natDegree := by
    rw [hV.1]
    exact hU.trans_lt (by rw [pow_succ (2:ℕ) (j+1)]; have := Nat.two_pow_pos (j+1); omega)
  have hM : M.natDegree=2^(j+2) ∧ M.Monic :=
    ⟨(natDegree_add_eq_left_of_natDegree_lt hlt).trans hV.1,hV.2.add_of_left (degree_lt_degree hlt)⟩
  have hQsum : (Q+M).natDegree=2^(j+2) := by
    apply natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_add_le _ _).trans (max_le hQ.1.le hM.1.le))
    have hqc : Q.coeff (2^(j+2))=1 := hQ.1 ▸ hQ.2.coeff_natDegree
    have hmc : M.coeff (2^(j+2))=1 := hM.1 ▸ hM.2.coeff_natDegree
    rw [coeff_add,hqc,hmc]
    norm_num
  have hDiff : (Q-M).natDegree=0 := by
    by_cases he:Q-M=0
    · rw [he,natDegree_zero]
    · have hne : Q+M≠0 := by
        intro hh
        rw [hh,natDegree_zero] at hQsum
        have := Nat.two_pow_pos (j+2)
        omega
      have hm := canonicalSpace_degree hSQ
      have heq : Q^2-M^2=(Q-M)*(Q+M) := by ring
      rw [heq,natDegree_mul he hne,hQsum] at hm
      omega
  have he := eq_C_of_natDegree_eq_zero hDiff
  have hconst : M.coeff 0=0 := by
    unfold M V U
    rw [coeff_add,canonicalFlag_constant,gateU_const,add_zero]
  have he' : Q-M=C (Q.coeff 0) := by simpa [coeff_sub,hconst] using he
  change Q-C (Q.coeff 0)-V=U
  linear_combination he'

#print axioms squareRootRec_degree_monic
#print axioms canonical_descent_U
end
end MF01.General
