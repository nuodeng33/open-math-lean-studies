import ActualRowInverse
open Set Polynomial SignBudget
namespace MF01.General
noncomputable section

/-- The literal independent normalized data of GENERAL §2.
Only active finite row indices are consumed; unused raw slots are retained
by a separate padding-valued function. -/
structure CenteredData where
  a : ℝ
  b : ℝ
  lambda : ℝ
  c : ℕ→ℝ
  u : ℕ→ℕ→ℝ
  d : ℕ→ℕ→ℝ
  read : ℕ→ℝ
  pad : ℕ→ℕ→ℝ

def CenteredData.N (p:CenteredData) (j:ℕ) : Poly := canonicalFlag p.u p.d j

def CenteredData.U (p:CenteredData) (j:ℕ) : Poly :=
  if j≤1 then 0 else ∑ i:Fin j,C (p.u (j+1) i)*p.N i

def CenteredData.D (p:CenteredData) (j:ℕ) : Poly :=
  if j=0 then 0 else if j=1 then C p.b*X else ∑ i:Fin j,C (p.d (j+1) i)*p.N i

def CenteredData.operand (p:CenteredData) (j b:ℕ) : Poly :=
  p.N j+p.U j+(if b=0 then p.D j else -p.D j)+C (p.c (2*j+b))

def CenteredData.register (p:CenteredData) : ℕ→Poly
  | 0 => X+C (-p.a)
  | j+1 => p.operand j 0*p.operand j 1

def CenteredData.output (p:CenteredData) (m:ℕ) : Poly :=
  C p.lambda*p.N m+C (p.read 0)+∑ i:Fin m,C (p.read (i.val+1))*p.N i

lemma CenteredData.N_dm (p:CenteredData) (j:ℕ) :
    (p.N j).natDegree=2^j ∧ (p.N j).Monic := canonicalFlag_degree_monic p.u p.d j

lemma CenteredData.N_pivot (p:CenteredData) (j i:ℕ) :
    (p.N j).coeff (2^i)=if i=j then 1 else 0 := by
  by_cases hi:i≤j
  · exact canonicalFlag_pivot p.u p.d j i hi
  · rw [ite_eq_right (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by rw [(p.N_dm j).1]; exact Nat.pow_lt_pow_right (by decide : 1<2) (by omega))

lemma CenteredData.N_constant (p:CenteredData) (j:ℕ) : (p.N j).coeff 0=0 :=
  canonicalFlag_constant p.u p.d j

lemma CenteredData.canonical_self (p:CenteredData) (j:ℕ) :
    canonicalizeRegisters p.N j=p.N j := by
  rw [canonicalizeRegisters]
  dsimp only
  rw [p.N_constant,map_zero,sub_zero]
  have hsum : (∑ i:Fin j,C ((p.N j).coeff (2^i.val))*canonicalizeRegisters p.N i)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [p.N_pivot,ite_eq_right (by have := i.isLt; omega),map_zero,zero_mul]
  rw [hsum,sub_zero]

lemma CenteredData.expand (p:CenteredData) (j:ℕ) (W:Poly) (hW:W∈registerSpan p.N j) :
    W = C (W.coeff 0)+∑ i:Fin (j+1),C (W.coeff (2^i.val))*p.N i := by
  have H := (canonicalExpand_eq p.N (fun i=>(p.N_dm i).1) (fun i=>(p.N_dm i).2) j W hW).symm
  simpa only [canonicalExpand,p.canonical_self] using H

lemma CenteredData.U_mem (p:CenteredData) (j:ℕ) : p.U j∈registerSpan p.N j := by
  unfold U
  split
  · exact Submodule.zero_mem _
  · apply Submodule.sum_mem
    intro i _
    rw [←smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (registerSpan_register _ i.isLt.le)

lemma CenteredData.D_mem (p:CenteredData) (j:ℕ) : p.D j∈registerSpan p.N j := by
  unfold D
  split
  · exact Submodule.zero_mem _
  · split
    · rw [←smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (show X∈registerSpan p.N j from by
        simpa [N,canonicalFlag] using registerSpan_register p.N (show 0≤j by omega))
    · apply Submodule.sum_mem
      intro i _
      rw [←smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (registerSpan_register _ i.isLt.le)

lemma CenteredData.operand_mem (p:CenteredData) (j b:ℕ) :
    p.operand j b∈registerSpan p.N j := by
  unfold operand
  apply Submodule.add_mem _ _ (registerSpan_C _ _ _)
  apply Submodule.add_mem _ (Submodule.add_mem _ (registerSpan_register _ le_rfl) (p.U_mem j))
  split
  · exact p.D_mem j
  · exact Submodule.neg_mem _ (p.D_mem j)

lemma CenteredData.output_mem (p:CenteredData) (m:ℕ) :
    p.output m∈registerSpan p.N m := by
  unfold output
  have htop : C p.lambda*p.N m∈registerSpan p.N m := by
    rw [←smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (registerSpan_register _ le_rfl)
  apply Submodule.add_mem _ (Submodule.add_mem _ htop (registerSpan_C _ _ _))
  apply Submodule.sum_mem
  intro i _
  rw [←smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (registerSpan_register _ i.isLt.le)

lemma CenteredData.operand_top (p:CenteredData) (j b:ℕ) :
    (p.operand j b).coeff (2^j)=1 := by
  have hu : (p.U j).coeff (2^j)=0 := by
    unfold U
    split
    · simp
    · rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i _
      rw [coeff_C_mul,p.N_pivot,ite_eq_right (by have := i.isLt; omega),mul_zero]
  have hd : (p.D j).coeff (2^j)=0 := by
    unfold D
    split
    · simp
    · split
      · rename_i h
        subst j
        simp
      · rw [finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro i _
        rw [coeff_C_mul,p.N_pivot,ite_eq_right (by have := i.isLt; omega),mul_zero]
  unfold operand
  simp only [coeff_add,p.N_pivot,hu,add_zero,coeff_C]
  simp only [ite_true]
  have hpos : (2:ℕ)^j≠0 := (Nat.two_pow_pos j).ne'
  by_cases hb : b=0 <;> simp [hb,hd]

end
end MF01.General
