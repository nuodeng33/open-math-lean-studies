import LowReplacement
namespace MF01.General
open Polynomial
noncomputable section

theorem canonicalSpace_expand_exact (u d:ℕ→ℕ→ℝ) (j:ℕ) (W:P)
    (h:W∈canonicalSpace u d j) :
    W=C (W.coeff 0)+∑ i:Fin (j+1),C (W.coeff (2^i.val))*canonicalFlag u d i := by
  obtain ⟨c,a,rfl⟩ := h
  have h0 : (C c+∑ i:Fin (j+1),C (a i)*canonicalFlag u d i).coeff 0=c := by
    rw [coeff_add,coeff_C_zero,canonicalSpace_constCoeff,add_zero]
  have hp (i:Fin (j+1)) : (C c+∑ l:Fin (j+1),C (a l)*canonicalFlag u d l).coeff (2^i.val)=a i := by
    rw [coeff_add,coeff_C,finsetSum_coeff]
    simp only [(Nat.two_pow_pos i.val).ne',ite_false,zero_add]
    rw [Finset.sum_eq_single i]
    · rw [coeff_C_mul,canonicalFlag_pivot u d i i le_rfl]
      simp
    · intro l _ hne
      have hlne : i.val≠l.val := fun e=>hne (Fin.ext e.symm)
      rw [coeff_C_mul]
      by_cases hle : i.val ≤ l.val
      · simp [canonicalFlag_pivot u d l i hle,hlne]
      · have hd : (canonicalFlag u d l).natDegree=2^l.val := (canonicalFlag_degree_monic u d l).1
        have hz : (canonicalFlag u d l).coeff (2^i.val)=0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact Nat.pow_lt_pow_right (by decide : 1<2) (by omega))
        rw [hz,mul_zero]
    · simp
  rw [h0]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hp]

def candidateD (u d d' : ℕ→ℕ→ℝ) (j:ℕ) : P :=
  ∑ i:Fin (j+2),C (d' (j+3) i)*canonicalFlag u d i

theorem redFlag_congr (N M:ℕ→P) (j:ℕ) (W:P)
    (h:∀ i<j,N i=M i) : redFlagLinear N j W=redFlagLinear M j W := by
  rw [redFlag_apply,redFlag_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [h i i.isLt]

theorem canonicalFlag_step_red (u d:ℕ→ℕ→ℝ) (j:ℕ) :
    canonicalFlag u d (j+3)=redFlagLinear (canonicalFlag u d) (j+3)
      ((canonicalFlag u d (j+2)+gateU u d j)^2-gateD u d j^2) := by
  rw [redFlag_apply,canonicalFlag]
  rfl

/-- Substituting earlier D vectors with the same square modulo the
previous span preserves every actual canonical gate, by induction. -/
theorem canonicalFlag_replace (u d d':ℕ→ℕ→ℝ) (m:ℕ)
    (h:∀ j : ℕ, j+3 ≤ m → (candidateD u d d' j)^2-(gateD u d j)^2∈canonicalSpace u d (j+2))
    (j:ℕ) (hj:j≤m) : canonicalFlag u d' j=canonicalFlag u d j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _|_|_|j
    · simp [canonicalFlag]
    · simp [canonicalFlag]
    · simp [canonicalFlag]
    · have hN (i:ℕ) (hi:i<j+3) : canonicalFlag u d' i=canonicalFlag u d i := ih i hi (by omega)
      have hU : gateU u d' j=gateU u d j := by
        unfold gateU
        apply Finset.sum_congr rfl
        intro i _
        rw [hN i (by omega)]
      have hD : gateD u d' j=candidateD u d d' j := by
        unfold gateD candidateD
        apply Finset.sum_congr rfl
        intro i _
        rw [hN i (by omega)]
      rw [canonicalFlag_step_red u d' j,canonicalFlag_step_red u d j,hN (j+2) (by omega),hU,hD]
      rw [redFlag_congr _ _ _ _ hN]
      have hz := redFlag_kills_space (u:=u) (d:=d) (j:=j+3) (by omega) (h j hj)
      rw [map_sub] at hz
      rw [map_sub,map_sub,sub_eq_zero.mp hz]

def dTable (D:ℕ→P) (j i:ℕ) : ℝ := (D j).coeff (2^i)

theorem candidateD_from_table (u d:ℕ→ℕ→ℝ) (D:ℕ→P) (j:ℕ)
    (hm:D (j+3)∈canonicalSpace u d (j+1)) (h0:(D (j+3)).coeff 0=0) :
    candidateD u d (dTable D) j=D (j+3) := by
  have H := canonicalSpace_expand_exact u d (j+1) (D (j+3)) hm
  rw [h0,map_zero,zero_add] at H
  exact H.symm

/-- The reconstructed D coefficients are sufficient for the whole
canonical computation whenever recovered remainder identities hold. -/
theorem replace_by_remainders (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (hf:topPlus u d m F)
    (D:ℕ→P)
    (hmem:∀ j : ℕ, j+3 ≤ m → D (j+3)∈canonicalSpace u d (j+1))
    (h0:∀ j : ℕ, j+3 ≤ m → (D (j+3)).coeff 0=0)
    (hR:∀ j : ℕ, j+3 ≤ m → recoverAt m F (j+3)-(recoverAt m F (j+2))^2+D (j+3)^2∈canonicalSpace u d (j+2))
    (j:ℕ) (hj:j≤m) : canonicalFlag u (dTable D) j=canonicalFlag u d j := by
  apply canonicalFlag_replace u d _ m ?_ j hj
  intro k hk
  rw [candidateD_from_table u d D k (hmem k hk) (h0 k hk)]
  have hprev : recoverAt m F (k+3)-(recoverAt m F (k+2))^2+gateD u d k^2∈canonicalSpace u d (k+2) := by
    have H := (recovered_remainder u d m F hf (k+3) (by omega) hk).2
    exact H
  have he : D (k+3)^2-gateD u d k^2 =
      (recoverAt m F (k+3)-(recoverAt m F (k+2))^2+D (k+3)^2)-
      (recoverAt m F (k+3)-(recoverAt m F (k+2))^2+gateD u d k^2) := by ring
  rw [he]
  exact canonicalSpace_sub (hR k hk) hprev

#print axioms canonicalSpace_expand_exact
#print axioms canonicalFlag_replace
#print axioms replace_by_remainders
end
end MF01.General
