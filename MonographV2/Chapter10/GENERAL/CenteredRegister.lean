import CenteredData
open Set Polynomial SignBudget
namespace MF01.General
noncomputable section

lemma CenteredData.span_degree (p:CenteredData) {j:ℕ} {W:Poly}
    (h:W∈registerSpan p.N j) : W.natDegree≤2^j := by
  obtain ⟨v,hv⟩ := registerSpan_has_row p.N j W h
  rw [←hv]
  exact evalRegisterRow_degree (fun i=>(p.N_dm i).1) j v

lemma CenteredData.centerProduct_diff (p:CenteredData) (j:ℕ) :
    (p.N j+p.U j)^2-(p.D j)^2-p.N (j+1)∈registerSpan p.N j := by
  rcases j with _|_|k
  · simp [N,U,D,canonicalFlag]
  · have he : (p.N 1+p.U 1)^2-(p.D 1)^2-p.N 2 = -(C (p.b^2)*p.N 1) := by
      simp [N,U,D,canonicalFlag,map_pow]
      ring
    rw [he]
    apply Submodule.neg_mem
    rw [←smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (registerSpan_register _ le_rfl)
  · let W := (p.N (k+2)+p.U (k+2))^2-(p.D (k+2))^2
    have he : W-p.N (k+3)=C (W.coeff 0)+∑ i:Fin (k+2+1),C (W.coeff (2^i.val))*p.N i := by
      unfold N
      rw [canonicalFlag]
      have hu : p.U (k+2)=∑ i:Fin (k+2),C (p.u (k+3) i)*p.N i := by simp [U,show ¬k+2≤1 by omega]
      have hd : p.D (k+2)=∑ i:Fin (k+2),C (p.d (k+3) i)*p.N i := by
        simp [D,show k+2≠1 by omega]
      unfold W
      rw [hu,hd]
      change _-(_-C (((p.N (k+2)+∑ i:Fin (k+2),C (p.u (k+3) i)*p.N i)^2-
        (∑ i:Fin (k+2),C (p.d (k+3) i)*p.N i)^2).coeff 0)-_)=_
      simp only [N]
      abel
    change W-p.N (k+3)∈registerSpan p.N (k+2)
    rw [he]
    apply Submodule.add_mem _ (registerSpan_C _ _ _)
    apply Submodule.sum_mem
    intro i _
    rw [←smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (registerSpan_register _ (by have := i.isLt; omega))

lemma CenteredData.register_diff (p:CenteredData) (j:ℕ) :
    p.register (j+1)-p.N (j+1) ∈ registerSpan p.N j := by
  let A := p.N j+p.U j
  let D := p.D j
  let c := p.c (2*j)
  let d := p.c (2*j+1)
  have he : p.register (j+1)-p.N (j+1)=
    (A^2-D^2-p.N (j+1))+C c*(A-D)+C d*(A+D)+C (c*d) := by
    unfold register operand A D c d
    simp [map_mul]
    ring
  rw [he]
  have hA : A∈registerSpan p.N j := Submodule.add_mem _ (registerSpan_register _ le_rfl) (p.U_mem j)
  have hD : D∈registerSpan p.N j := p.D_mem j
  have h1 : C c*(A-D)∈registerSpan p.N j := by
    rw [←smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hA hD)
  have h2 : C d*(A+D)∈registerSpan p.N j := by
    rw [←smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hA hD)
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (p.centerProduct_diff j) h1) h2) (registerSpan_C _ _ _)

theorem CenteredData.register_dm (p:CenteredData) (j:ℕ) :
    (p.register j).natDegree=2^j ∧ (p.register j).Monic := by
  cases j with
  | zero => exact ⟨natDegree_X_add_C _,monic_X_add_C _⟩
  | succ j =>
    let W := p.register (j+1)-p.N (j+1)
    have hW : W.natDegree≤2^j := p.span_degree (p.register_diff j)
    have hN := p.N_dm (j+1)
    have hl : W.natDegree<(p.N (j+1)).natDegree := by
      rw [hN.1]
      exact hW.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) (by omega))
    have he : p.register (j+1)=p.N (j+1)+W := by unfold W; abel
    rw [he]
    exact ⟨(natDegree_add_eq_left_of_natDegree_lt hl).trans hN.1,hN.2.add_of_left (degree_lt_degree hl)⟩

theorem CenteredData.canonical_register (p:CenteredData) (j:ℕ) :
    canonicalizeRegisters p.register j=p.N j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => rw [canonicalizeRegisters]; simp [register,N,canonicalFlag]
    | succ j =>
      let W := p.register (j+1)-p.N (j+1)
      have he : W=C (W.coeff 0)+∑ i:Fin (j+1),C (W.coeff (2^i.val))*p.N i := p.expand j W (p.register_diff j)
      have hconst : (W.coeff 0)=(p.register (j+1)).coeff 0 := by unfold W; rw [coeff_sub,p.N_constant,sub_zero]
      have hcoeff : ∀ i:Fin (j+1), W.coeff (2^i.val)=(p.register (j+1)).coeff (2^i.val) := by
        intro i
        unfold W
        rw [coeff_sub,p.N_pivot,ite_eq_right (by have := i.isLt; omega),sub_zero]
      rw [canonicalizeRegisters]
      dsimp only
      have hs : (∑ i:Fin (j+1),C ((p.register (j+1)).coeff (2^i.val))*canonicalizeRegisters p.register i)=
          ∑ i:Fin (j+1),C (W.coeff (2^i.val))*p.N i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hcoeff i,ih i i.isLt]
      rw [hs,←hconst]
      calc
        _ = p.register (j+1)-(C (W.coeff 0)+∑ i:Fin (j+1),C (W.coeff (2^i.val))*p.N i) := by abel
        _ = p.register (j+1)-W := by rw [←he]
        _ = p.N (j+1) := by unfold W; abel

theorem CenteredData.register_span_eq (p:CenteredData) (j:ℕ) :
    registerSpan p.register j=registerSpan p.N j := by
  rw [←registerSpan_canonical_eq p.register]
  congr 1
  funext i
  exact p.canonical_register i

end
end MF01.General
