import RecursiveFlag
namespace MF01.General
open Polynomial
noncomputable section

theorem weighted_degree {n B:ℕ} (f:Fin n→P) (a:Fin n→ℝ)
    (h:∀i,(f i).natDegree≤B) :
    (∑ i:Fin n,C (a i)*f i).natDegree≤B := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le.trans (by simpa using h i)

theorem canonicalFlag_degree_monic (u d : ℕ→ℕ→ℝ) (j:ℕ) :
    (canonicalFlag u d j).natDegree=2^j ∧ (canonicalFlag u d j).Monic := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _|_|_|j
    · simp [canonicalFlag]
    · simp [canonicalFlag]
    · simp [canonicalFlag]
    · let V := canonicalFlag u d (j+2)
      let U := ∑ i : Fin (j+2), C (u (j+3) i)*canonicalFlag u d i
      let D := ∑ i : Fin (j+2), C (d (j+3) i)*canonicalFlag u d i
      let W := (V+U)^2-D^2
      let R := ∑ i : Fin (j+3), C (W.coeff (2^i.val))*canonicalFlag u d i
      have hV : V.natDegree=2^(j+2) ∧ V.Monic := ih (j+2) (by omega)
      have hbound : ∀ i : Fin (j+2), (canonicalFlag u d i).natDegree≤2^(j+1) := by
        intro i
        rw [(ih i (by omega)).1]
        exact Nat.pow_le_pow_right (by decide : 2>0) (by omega)
      have hU : U.natDegree≤2^(j+1) := weighted_degree _ _ hbound
      have hD : D.natDegree≤2^(j+1) := weighted_degree _ _ hbound
      have hpow : (2:ℕ)^(j+1)<2^(j+2) := by rw [pow_succ (2:ℕ) (j+1)]; have := Nat.two_pow_pos (j+1); omega
      have hUV : U.natDegree<V.natDegree := hU.trans_lt (hV.1.symm ▸ hpow)
      have hVU : (V+U).natDegree=2^(j+2) := (natDegree_add_eq_left_of_natDegree_lt hUV).trans hV.1
      have hmVU : (V+U).Monic := hV.2.add_of_left (degree_lt_degree hUV)
      have hsq : ((V+U)^2).natDegree=2^(j+3) := by rw [natDegree_pow,hVU,pow_succ (2:ℕ) (j+2),mul_comm]
      have hmSQ := hmVU.pow 2
      have hDsq : (D^2).natDegree≤2^(j+2) := by rw [natDegree_pow,pow_succ (2:ℕ) (j+1)]; omega
      have hpow' : (2:ℕ)^(j+2)<2^(j+3) := by rw [pow_succ (2:ℕ) (j+2)]; have := Nat.two_pow_pos (j+2); omega
      have hlt : (D^2).natDegree<((V+U)^2).natDegree := by rw [hsq]; exact hDsq.trans_lt hpow'
      have hW : W.natDegree=2^(j+3) := (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hsq
      have hmW : W.Monic := hmSQ.sub_of_left (degree_lt_degree hlt)
      have hR : R.natDegree≤2^(j+2) := by
        apply weighted_degree
        intro i
        rw [(ih i (by omega)).1]
        exact Nat.pow_le_pow_right (by decide : 2>0) (by omega)
      have hconst : (C (W.coeff 0)).natDegree<W.natDegree := by rw [hW]; simp
      have hW0 : (W-C (W.coeff 0)).natDegree=2^(j+3) := (natDegree_sub_eq_left_of_natDegree_lt hconst).trans hW
      have hmW0 : (W-C (W.coeff 0)).Monic := hmW.sub_of_left (degree_lt_degree hconst)
      have hRlt : R.natDegree<(W-C (W.coeff 0)).natDegree := by rw [hW0]; exact hR.trans_lt hpow'
      simp only [canonicalFlag]
      change (W-C (W.coeff 0)-R).natDegree=2^(j+3) ∧ (W-C (W.coeff 0)-R).Monic
      exact ⟨(natDegree_sub_eq_left_of_natDegree_lt hRlt).trans hW0,hmW0.sub_of_left (degree_lt_degree hRlt)⟩

#print axioms canonicalFlag_degree_monic
end
end MF01.General
