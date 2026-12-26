import CommonCandidates
namespace MF01.General
open Polynomial Set
noncomputable section
def recoverU (F:P) (m k:ℕ) : P :=
  recoverAt m F (k+2)-C ((recoverAt m F (k+2)).coeff 0)-recoverFlags F m (k+2)
def uTable (F:P) (m l i:ℕ) : ℝ := (recoverU F m (l-3)).coeff (2^i)
theorem recoverU_exact (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (h:topPlus u d m F) (k:ℕ) (hk:k+3≤m) :
    recoverU F m k=gateU u d k := by
  have H:=recovered_topPlus u d m F h (k+3) (by omega) hk
  have he:recoverAt m F (k+3)=canonicalFlag u d (k+3)+(recoverAt m F (k+3)-canonicalFlag u d (k+3)):=by ring
  have hU:=canonical_descent_U u d k _ _ he H
  unfold recoverU
  rw [recoverFlags_exact u d m F h _ (by omega : k+2≤m)]
  have hadj:=recoverAt_adjacent m (k+3) (by omega) hk F
  change recoverAt m F (k+2)=squareRootRec (recoverAt m F (k+3)) (2^(k+2)) at hadj
  rw [hadj]
  exact hU
theorem canonicalSum_coeff (u d:ℕ→ℕ→ℝ) (j:ℕ) (a:Fin (j+1)→ℝ) (i:Fin (j+1)) :
    (∑ l:Fin (j+1),C (a l)*canonicalFlag u d l).coeff (2^i.val)=a i := by
  rw [finsetSum_coeff,Finset.sum_eq_single i]
  · rw [coeff_C_mul,canonicalFlag_pivot u d i i le_rfl]
    simp
  · intro l _ hne
    have hlne:i.val≠l.val:=fun e=>hne (Fin.ext e.symm)
    rw [coeff_C_mul]
    by_cases hle:i.val≤l.val
    · simp [canonicalFlag_pivot u d l i hle,hlne]
    · have hd: (canonicalFlag u d l).natDegree=2^l.val := (canonicalFlag_degree_monic u d l).1
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact Nat.pow_lt_pow_right (by decide : 1<2) (by omega)),mul_zero]
  · simp
theorem uTable_exact (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (h:topPlus u d m F) (k i:ℕ) (hk:k+3≤m) (hi:i<k+2) :
    uTable F m (k+3) i=u (k+3) i := by
  unfold uTable
  rw [Nat.add_sub_cancel,recoverU_exact u d m F h k hk]
  exact canonicalSum_coeff u d (k+1) (fun l=>u (k+3) l) ⟨i,by omega⟩
theorem gateD_coeff (u d:ℕ→ℕ→ℝ) (k i:ℕ) (hi:i<k+2) :
    (gateD u d k).coeff (2^i)=d (k+3) i :=
  canonicalSum_coeff u d (k+1) (fun l=>d (k+3) l) ⟨i,by omega⟩
theorem canonicalFlag_active_congr (u u' d d':ℕ→ℕ→ℝ) (m:ℕ)
    (hu:∀ k i,k+3≤m → i<k+2 → u (k+3) i=u' (k+3) i)
    (hd:∀ k i,k+3≤m → i<k+2 → d (k+3) i=d' (k+3) i)
    (j:ℕ) (hj:j≤m) : canonicalFlag u d j=canonicalFlag u' d' j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _|_|_|k
    · simp [canonicalFlag]
    · simp [canonicalFlag]
    · simp [canonicalFlag]
    · have hN (r:ℕ) (hr:r<k+3):canonicalFlag u d r=canonicalFlag u' d' r:=ih r hr (by omega)
      have hU:gateU u d k=gateU u' d' k:=by
        unfold gateU
        apply Finset.sum_congr rfl
        intro i _
        rw [hu k i hj (by omega),hN i (by omega)]
      have hD:gateD u d k=gateD u' d' k:=by
        unfold gateD
        apply Finset.sum_congr rfl
        intro i _
        rw [hd k i hj (by omega),hN i (by omega)]
      rw [canonicalFlag_step_red,canonicalFlag_step_red,hN (k+2) (by omega),hU,hD,redFlag_congr _ _ _ _ hN]

theorem table_reconstructed_flags (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (h:topPlus u d m F) (D:ℕ→P)
    (hmem:∀ k,k+3≤m → D (k+3)∈canonicalSpace u d (k+1))
    (h0:∀ k,k+3≤m → (D (k+3)).coeff 0=0)
    (hR:∀ k,k+3≤m → recoverAt m F (k+3)-(recoverAt m F (k+2))^2+(D (k+3))^2∈canonicalSpace u d (k+2))
    (j:ℕ) (hj:j≤m) : canonicalFlag (uTable F m) (dTable D) j=canonicalFlag u d j := by
  have H:=replace_by_remainders u d m F h D hmem h0 hR j hj
  rw [← H]
  exact canonicalFlag_active_congr _ _ _ _ m (fun k i hk hi=>uTable_exact u d m F h k i hk hi) (fun _ _ _ _=>rfl) j hj
variable {P₀:Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
theorem uTable_smooth {F:P₀→P} (hF:CoeffSmooth F) (m l i:ℕ):
    ContDiff ℝ 1 (fun q=>uTable (F q) m l i) := by
  have hQ:=recoverAt_smooth hF m (l-3+2)
  exact coeffSmooth_sub (coeffSmooth_sub hQ (coeffSmooth_C (hQ 0))) (recoverFlags_smooth hF m (l-3+2)) (2^i)
#print axioms table_reconstructed_flags
#print axioms uTable_smooth
end
end MF01.General
