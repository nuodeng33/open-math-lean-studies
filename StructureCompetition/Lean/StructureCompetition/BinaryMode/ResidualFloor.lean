module

public import StructureCompetition.BinaryMode.Residual

/-! On the residual block the operator norm of the off-diagonal term is at most the cutoff. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n k d : ℕ} {T : Tensor m n} {D : Tensor k n}

theorem legs_norm (a b : Vec n) :
    ‖standard 2 0 ⊗ₜ[ℝ] a + standard 2 1 ⊗ₜ[ℝ] b‖^2=‖a‖^2+‖b‖^2 := by
  have h (x y : Domain n) : ‖x+y‖^2=‖x‖^2+2*⟪x,y⟫+‖y‖^2 := norm_add_sq_real x y
  rw [h,TensorProduct.inner_tmul,standard_inner,ite_eq_right (by decide)]
  simp

theorem offset_norm (hw : Whole T D) (z : Domain n) :
    ‖offset T D z‖^2=‖crossBlock T D (part n (standard 2 1) z)‖^2+
      ‖crossBlock T D (part n (standard 2 0) z)‖^2 := by
  have h : offset T D z =
      standard 2 0 ⊗ₜ[ℝ] crossBlock T D (part n (standard 2 1) z) +
      standard 2 1 ⊗ₜ[ℝ] (-crossBlock T D (part n (standard 2 0) z)) := by
    conv_lhs => rw [split_domain (standard 2) z,map_add,block_zero _ (offset_symm _ _)
      (offset_null hw),block_one _ (offset_symm _ _) (offset_null hw)]
    rw [add_comm,tmul_neg]
    rfl
  rw [h,legs_norm,norm_neg]

namespace SkewSet
variable (P : SkewSet (crossBlock T D) d)

def Free (z : Domain n) := (∀ i, ⟪P.high i,z⟫=0) ∧ (∀ i, ⟪P.low i,z⟫=0)

theorem free_parts {z : Domain n} (hf : P.Free z) :
    part n (standard 2 0) z ∈ P.rest ∧ part n (standard 2 1) z ∈ P.rest := by
  have h (i) := twin_perp (a := P.fstLeg) (b := P.sndLeg) i (hf.1 i) (hf.2 i)
  constructor
  · apply P.rest_left
    intro i
    rw [real_inner_comm,part_inner,dcomm]
    exact (h i).1
  · apply P.rest_right
    intro i
    rw [real_inner_comm,part_inner,dcomm]
    exact (h i).2

theorem free_offset (hw : Whole T D) {z : Domain n} (hf : P.Free z) :
    ‖offset T D z‖ ≤ P.τ*‖z‖ := by
  have h (x : Vec n) (hx : x∈P.rest) : ‖crossBlock T D x‖^2 ≤ P.τ^2*‖x‖^2 := by
    obtain ⟨a,b⟩ := (P.rest_iff x).mp hx
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (P.residual x a b) 2
  have hr := P.free_parts hf
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg P.pos (norm_nonneg _))).mp
  rw [offset_norm hw,mul_pow]
  conv_rhs => rhs;rw [split_domain (standard 2) z,legs_norm]
  linarith only [h _ hr.1,h _ hr.2]

theorem free_floor (hw : Whole T D) {z : Domain n} (hf : P.Free z) :
    (1-P.τ)*‖z‖^2 ≤ ‖joint T D z‖^2 := by
  have hh := (abs_real_inner_le_norm (offset T D z) z).trans
    (mul_le_mul_of_nonneg_right (P.free_offset hw hf) (norm_nonneg _))
  rw [←real_inner_self_eq_norm_sq (joint T D z),joint_offset,domain_inner_sq]
  linarith only [(abs_le.mp hh).1]

theorem free_zero (hw : Whole T D) (hd : n=2*d+1) {z : Domain n} (hf : P.Free z) :
    offset T D z=0 := by
  obtain ⟨ha,hb⟩ := P.free_parts hf
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [offset_norm hw,P.last_line (cross_alt hw) hd _ ha,P.last_line (cross_alt hw) hd _ hb]
  simp

end SkewSet

end
end StructureCompetition.BinaryMode
