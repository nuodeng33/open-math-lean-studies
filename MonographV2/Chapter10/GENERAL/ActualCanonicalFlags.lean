import ActualCenterFinal
open Set Polynomial SignBudget
namespace MF01.General
noncomputable section

def actualUcoeff {m:ℕ} (z:NormalizedSource m) (i k:ℕ) : ℝ :=
  ((shiftedLine z (actualCenter z) (i-1) (2*(i-1))).coeff (2^k)+
    (shiftedLine z (actualCenter z) (i-1) (2*(i-1)+1)).coeff (2^k))/2

def actualDcoeff {m:ℕ} (z:NormalizedSource m) (i k:ℕ) : ℝ :=
  ((shiftedLine z (actualCenter z) (i-1) (2*(i-1))).coeff (2^k)-
    (shiftedLine z (actualCenter z) (i-1) (2*(i-1)+1)).coeff (2^k))/2

/-- Actual original normalized wires (at the manuscript's output-dependent
centering) have exactly the recursive canonical basis in formula (3). -/
theorem actualCanonical_eq_flag {m:ℕ} (z:NormalizedSource m) (hm:2≤m) (j:ℕ) (hj:j≤m) :
    actualCanonical z (actualCenter z) j = canonicalFlag (actualUcoeff z) (actualDcoeff z) j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _|_|_|k
    · rw [actualCanonical_zero]; simp [canonicalFlag]
    · rw [actualCanonical_one]; simp [canonicalFlag]
    · rw [actualCanonical_two z hm]; simp [canonicalFlag]
    · have hk : k+2<m := by omega
      rw [actualCanonical_succ m z (actualCenter z) hk,extractedU_expand z _ hk,extractedD_expand z _ hk]
      let V := canonicalFlag (actualUcoeff z) (actualDcoeff z) (k+2)
      let U := ∑ i:Fin (k+2),C (actualUcoeff z (k+3) i)*canonicalFlag (actualUcoeff z) (actualDcoeff z) i
      let D := ∑ i:Fin (k+2),C (actualDcoeff z (k+3) i)*canonicalFlag (actualUcoeff z) (actualDcoeff z) i
      let W := (V+U)^2-D^2
      have hf : ∀ i:Fin (k+2),actualCanonical z (actualCenter z) i =
          canonicalFlag (actualUcoeff z) (actualDcoeff z) i :=
        fun i => ih i (by omega) (by omega)
      have hV := ih (k+2) (by omega) (by omega)
      rw [hV]
      have hU : (∑ i:Fin (k+2), C (((shiftedLine z (actualCenter z) (k+2) (2*(k+2))).coeff (2^i.val)+
        (shiftedLine z (actualCenter z) (k+2) (2*(k+2)+1)).coeff (2^i.val))/2)*actualCanonical z (actualCenter z) i)=U := by
        unfold U
        apply Finset.sum_congr rfl
        intro i _
        rw [hf i]
        rfl
      have hD : (∑ i:Fin (k+2), C (((shiftedLine z (actualCenter z) (k+2) (2*(k+2))).coeff (2^i.val)-
        (shiftedLine z (actualCenter z) (k+2) (2*(k+2)+1)).coeff (2^i.val))/2)*actualCanonical z (actualCenter z) i)=D := by
        unfold D
        apply Finset.sum_congr rfl
        intro i _
        rw [hf i]
        rfl
      rw [hU,hD]
      change canonicalReduce (rawRegister z (actualCenter z)) (k+2) W = _
      unfold canonicalReduce canonicalExpand
      rw [canonicalFlag]
      change W-(C (W.coeff 0)+∑ i:Fin (k+3),C (W.coeff (2^i.val))*actualCanonical z (actualCenter z) i) =
        W-C (W.coeff 0)-∑ i:Fin (k+3),C (W.coeff (2^i.val))*canonicalFlag (actualUcoeff z) (actualDcoeff z) i
      have he : (∑ i:Fin (k+3),C (W.coeff (2^i.val))*actualCanonical z (actualCenter z) i)=
         ∑ i:Fin (k+3), C (W.coeff (2^i.val))*canonicalFlag (actualUcoeff z) (actualDcoeff z) i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ih i i.isLt (by omega)]
      rw [he]
      abel

end
end MF01.General
