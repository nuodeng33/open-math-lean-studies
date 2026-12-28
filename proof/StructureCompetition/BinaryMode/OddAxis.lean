module

public import StructureCompetition.BinaryMode.OddWitness

/-! Discarding one further direction in the residual plane costs at most three deficits. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {n k d : ℕ} {T : Tensor n n} {D : Tensor k n}
namespace SkewSet
variable (P : SkewSet (crossBlock T D) d)

theorem axis_choice (hw : Whole T D) (hd : n=2*d+1) :
    ∃ z, ‖z‖=1 ∧ P.Free z ∧ ‖T z‖^2 ≤ 3*(energy D-1) := by
  obtain ⟨x,hx,hz,ho⟩ := P.kernel_perp hd
  let y := remainderOf P.high P.low x
  have h : 1-2*(energy D-1) ≤ ‖y‖^2 := P.odd_remainder hw hd hx hz ho
  have hy : P.Free y := perpendicular_remainder P.frames.1 P.frames.2.1 P.frames.2.2 x
  by_cases e : y=0
  · obtain ⟨z,hu,hf⟩ := P.free_unit hd
    refine ⟨z,hu,hf,?_⟩
    have h' := P.odd_residual hw hd hf
    rw [joint_sq,hu,one_pow] at h'
    rw [e,norm_zero] at h
    linarith only [h,h',sq_nonneg (‖D z‖)]
  let z := ‖y‖⁻¹ • y
  have hu : ‖z‖=1 := normalized e
  have hf : P.Free z := by
    constructor <;> intro i
    · rw [show z=‖y‖⁻¹ • y from rfl,dsmul_right,hy.1,mul_zero]
    · rw [show z=‖y‖⁻¹ • y from rfl,dsmul_right,hy.2,mul_zero]
  have he : ⟪D z,D x⟫=‖y‖ := by
    have eq := joint_offset T D z x
    rw [joint_inner,hz,inner_zero_right,zero_add,P.free_zero hw hd hf,inner_zero_left,zero_add] at eq
    rw [eq,show z=‖y‖⁻¹ • y from rfl,domain_inner_smul,
      show ⟪y,x⟫=‖y‖^2 from remainder_inner P.frames.1 P.frames.2.1 P.frames.2.2 x,
      sq,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr e)]
  have hq := pow_le_pow_left₀ (norm_nonneg y) (he.ge.trans (real_inner_le_norm _ _)) 2
  rw [mul_pow] at hq
  have hs := P.odd_residual hw hd hf
  rw [joint_sq,hu,one_pow] at hs
  have hδ : 0≤energy D-1 := P.cost_nonneg.trans (P.odd_cost hw hd rfl)
  have h₁ := mul_le_mul_of_nonneg_left (energy_unit D hx) (sq_nonneg (‖D z‖))
  have h₂ := mul_le_mul_of_nonneg_right (show ‖D z‖^2≤1 by
    linarith only [hs,sq_nonneg (‖T z‖)]) hδ
  exact ⟨z,hu,hf,by linarith only [h,hq,hs,h₁,h₂]⟩

end SkewSet

end
end StructureCompetition.BinaryMode
