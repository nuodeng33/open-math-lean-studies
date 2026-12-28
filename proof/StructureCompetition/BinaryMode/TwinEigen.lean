module

public import StructureCompetition.BinaryMode.TwinFrame

/-! The completed Gram operator on the high and low directions of each selected plane. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n k d : ℕ} {T : Tensor m n} {D : Tensor k n}

def crossBlock (T : Tensor m n) (D : Tensor k n) := upperBlock (standard 2) (offset T D)

theorem cross_alt (hw : Whole T D) : Alternating (crossBlock T D) :=
  upperBlock_alt _ (offset_symm T D) (offset_null hw)

theorem joint_offset (T : Tensor m n) (D : Tensor k n) (x y : Domain n) :
    ⟪joint T D x,joint T D y⟫=⟪offset T D x,y⟫+⟪x,y⟫ := by
  rw [joint_inner,offset_inner_domain,sub_add_cancel]

theorem cross_contraction (hw : Whole T D) (x : Vec n) :
    ‖crossBlock T D x‖≤‖x‖ := by
  let z := standard 2 1 ⊗ₜ[ℝ] x
  let w := standard 2 0 ⊗ₜ[ℝ] crossBlock T D x
  have hval : ⟪joint T D z,joint T D w⟫=‖crossBlock T D x‖^2 := by
    rw [joint_offset,show offset T D z=w from block_one (standard 2) (offset_symm _ _)
      (offset_null hw) x,domain_inner_sq]
    unfold w z
    rw [TensorProduct.norm_tmul,TensorProduct.inner_tmul,standard_inner,ite_eq_right (by decide),
      zero_mul,add_zero,OrthonormalBasis.norm_eq_one,one_mul]
  have hnorm (i : Fin 2) (y : Vec n) : ‖joint T D (standard 2 i ⊗ₜ[ℝ] y)‖=‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [joint_sq,hw,OrthonormalBasis.norm_eq_one,one_pow,one_mul]
  have he := real_inner_le_norm (joint T D z) (joint T D w)
  rw [hval,show ‖joint T D z‖=‖x‖ from hnorm _ _,show ‖joint T D w‖=‖crossBlock T D x‖
    from hnorm _ _,sq] at he
  by_cases h : crossBlock T D x=0
  · rw [h,norm_zero]
    exact norm_nonneg _
  exact le_of_mul_le_mul_right he (norm_pos_iff.mpr h)

namespace SkewSet
variable (P : SkewSet (crossBlock T D) d)

theorem off_left (hw : Whole T D) (i) :
    offset T D (P.fstLeg i)=P.value i • P.sndLeg i := by
  rw [fstLeg,sndLeg,block_zero (standard 2) (offset_symm _ _) (offset_null hw)]
  change -(standard 2 1 ⊗ₜ[ℝ] crossBlock T D (P.left i))=_
  rw [P.k_left,tmul_neg,tmul_smul,neg_neg]

theorem off_right (hw : Whole T D) (i) :
    offset T D (P.sndLeg i)=P.value i • P.fstLeg i := by
  rw [sndLeg,fstLeg,block_one (standard 2) (offset_symm _ _) (offset_null hw)]
  change standard 2 0 ⊗ₜ[ℝ] crossBlock T D (P.right i)=_
  rw [P.k_right,tmul_smul]

theorem high_offset (hw : Whole T D) (i) :
    offset T D (P.high i)=P.value i • P.high i := by
  rw [high,sumDir,map_smul,map_add,P.off_left hw,P.off_right hw]
  module

theorem low_offset (hw : Whole T D) (i) :
    offset T D (P.low i)=-(P.value i • P.low i) := by
  rw [low,diffDir,map_smul,map_sub,P.off_left hw,P.off_right hw]
  module

theorem high_eigen (hw : Whole T D) (i) (y : Domain n) :
    ⟪joint T D (P.high i),joint T D y⟫=(1+P.value i)*⟪P.high i,y⟫ := by
  rw [joint_offset,P.high_offset hw,domain_inner_smul]
  ring

theorem low_eigen (hw : Whole T D) (i) (y : Domain n) :
    ⟪joint T D (P.low i),joint T D y⟫=(1-P.value i)*⟪P.low i,y⟫ := by
  rw [joint_offset,P.low_offset hw,inner_neg_left,domain_inner_smul]
  ring

theorem low_sum (hw : Whole T D) : ∑ i, ‖T (P.low i)‖^2 ≤ P.cost := by
  apply Finset.sum_le_sum
  intro i _
  have h := P.low_eigen hw i (P.low i)
  rw [real_inner_self_eq_norm_sq,joint_sq,domain_inner_sq,P.frames.2.1.1,one_pow,mul_one] at h
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq h

end SkewSet

end
end StructureCompetition.BinaryMode
