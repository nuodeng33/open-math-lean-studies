import PackedCentered
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section
variable {m:ℕ} {p q:CenteredData}

lemma CenteredAgree.N (h:CenteredAgree m p q) {j:ℕ} (hj:j≤m) : p.N j=q.N j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _|_|_|k
    · simp [CenteredData.N,canonicalFlag]
    · simp [CenteredData.N,canonicalFlag]
    · simp [CenteredData.N,canonicalFlag]
    · have hV := ih (k+2) (by omega) (by omega)
      have hU : (∑ i:Fin (k+2), C (p.u (k+3) i)*p.N i)=
         ∑ i:Fin (k+2),C (q.u (k+3) i)*q.N i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [h.hu _ (by omega) hj _ (by have := i.isLt; omega),ih i (by omega) (by omega)]
      have hD : (∑ i:Fin (k+2), C (p.d (k+3) i)*p.N i)=
         ∑ i:Fin (k+2),C (q.d (k+3) i)*q.N i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [h.hd _ (by omega) hj _ (by have := i.isLt; omega),ih i (by omega) (by omega)]
      unfold CenteredData.N
      rw [canonicalFlag,canonicalFlag]
      simp only [CenteredData.N] at hV hU hD
      rw [hV,hU,hD]
      dsimp only
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hN := ih i i.isLt (by omega)
      simp only [CenteredData.N] at hN
      rw [hN]

lemma CenteredAgree.U (h:CenteredAgree m p q) {j:ℕ} (hj:j<m) : p.U j=q.U j := by
  unfold CenteredData.U
  split
  · rfl
  · apply Finset.sum_congr rfl
    intro i _
    rw [h.hu _ (by omega) (by omega) _ (by have := i.isLt; omega),h.N (by have := i.isLt; omega)]

lemma CenteredAgree.D (h:CenteredAgree m p q) {j:ℕ} (hj:j<m) : p.D j=q.D j := by
  unfold CenteredData.D
  split
  · rfl
  · split
    · rw [h.hb]
    · apply Finset.sum_congr rfl
      intro i _
      rw [h.hd _ (by omega) (by omega) _ (by have := i.isLt; omega),h.N (by have := i.isLt; omega)]

lemma CenteredAgree.operand (h:CenteredAgree m p q) {j b:ℕ} (hj:j<m) (hb:b<2) :
    p.operand j b=q.operand j b := by
  unfold CenteredData.operand
  rw [h.N hj.le,h.U hj,h.D hj,h.hc _ (by omega)]

lemma CenteredAgree.register (h:CenteredAgree m p q) {j:ℕ} (hj:j≤m) :
    p.register j=q.register j := by
  cases j with
  | zero => simp [CenteredData.register,h.ha]
  | succ j => rw [CenteredData.register,CenteredData.register,h.operand (j:=j) (b:=0) (by omega) (by decide),
      h.operand (j:=j) (b:=1) (by omega) (by decide)]

lemma CenteredAgree.output (h:CenteredAgree m p q) : p.output m=q.output m := by
  unfold CenteredData.output
  rw [h.hlam,h.N le_rfl,h.hr 0 (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [h.hr _ (by have := i.isLt; omega),h.N (by have := i.isLt; omega)]

theorem CenteredAgree.rows (h:CenteredAgree m p q) {r i:ℕ} (hr:r<2*m+1) (hi:i<m+2) :
    p.rows m r i=q.rows m r i := by
  unfold CenteredData.rows
  split
  · split
    · rw [h.operand (by omega) (by omega)]
      exact decodeRow_congr (fun j hj=>h.register (by omega)) _ _
    · exact h.hp r i (by omega) hi (by omega)
  · split
    · rw [h.output]
      exact decodeRow_congr (fun j hj=>h.register (by omega)) _ _
    · omega

theorem CenteredAgree.compile (h:CenteredAgree m p q) : p.compile m=q.compile m := by
  unfold CenteredData.compile encode
  funext k
  have hh:=k.isLt
  unfold width at hh
  exact h.rows (Nat.div_lt_of_lt_mul (hh.trans_eq (Nat.mul_comm _ _))) (Nat.mod_lt _ (by omega))

theorem packed_compile_extract {m:ℕ} (z:NormalizedSource m) (hm:2≤m) :
    (packedData m (packCentered m (centerExtract z))).compile m=z.val := by
  rw [(packedData_pack_agree hm _).compile,centerExtract_compile z hm]

end
end MF01.General
