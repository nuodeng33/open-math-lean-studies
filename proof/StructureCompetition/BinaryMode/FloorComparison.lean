module

public import StructureCompetition.BinaryMode.ResidualFloor

/-! Quadratic lower bound with explicit weights on the low frame. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n k d : ℕ} {T : Tensor m n} {D : Tensor k n}

namespace SkewSet

variable (P : SkewSet (crossBlock T D) d)

theorem trace_floor (hw : Whole T D) {c : ℝ} (hc : c≤1)
    (hb : ∀ z, P.Free z → c*‖z‖^2 ≤ ‖joint T D z‖^2) (x : Domain n) :
    c*‖x‖^2 - ∑ i, (c-(1-P.value i))*⟪P.low i,x⟫^2 ≤ ‖joint T D x‖^2 := by
  have hr := hb (remainderOf P.high P.low x)
    (perpendicular_remainder P.frames.1 P.frames.2.1 P.frames.2.2 x)
  rw [remainder_sq P.frames.1 P.frames.2.1 P.frames.2.2,
    remainder_image P.frames.1 P.frames.2.1 P.frames.2.2 (P.high_eigen hw) (P.low_eigen hw)] at hr
  have hp : c*(∑ i, ⟪P.high i,x⟫^2) ≤ ∑ i, (1+P.value i)*⟪P.high i,x⟫^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (hc.trans (le_add_of_nonneg_right (P.nonneg i))) (sq_nonneg _))
  have hl : ∑ i, (c-(1-P.value i))*⟪P.low i,x⟫^2 =
      c*(∑ i, ⟪P.low i,x⟫^2) - ∑ i, (1-P.value i)*⟪P.low i,x⟫^2 := by
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [hl]
  linarith only [hr,hp]

theorem odd_residual (hw : Whole T D) (hd : n=2*d+1) {z : Domain n} (hf : P.Free z) :
    ‖joint T D z‖^2=‖z‖^2 := by
  rw [←real_inner_self_eq_norm_sq (joint T D z),joint_offset,P.free_zero hw hd hf,
    inner_zero_left,domain_inner_sq,zero_add]

theorem high_remainder (hw : Whole T D) (hd : n=2*d+1) {x : Domain n}
    (hx : ∀ i, ⟪P.low i,x⟫=0) :
    ‖joint T D x‖^2=‖x‖^2 + ∑ i, P.value i*⟪P.high i,x⟫^2 := by
  have h : P.Free (remainderOf P.high P.low x) :=
    perpendicular_remainder P.frames.1 P.frames.2.1 P.frames.2.2 x
  have hq := P.odd_residual hw hd h
  rw [remainder_sq P.frames.1 P.frames.2.1 P.frames.2.2,
    remainder_image P.frames.1 P.frames.2.1 P.frames.2.2 (P.high_eigen hw) (P.low_eigen hw)] at hq
  simp only [hx,zero_pow (by decide : (2:ℕ)≠0),mul_zero,Finset.sum_const_zero,
    sub_zero,add_mul,one_mul,Finset.sum_add_distrib] at hq
  linarith only [hq]

end SkewSet

end
end StructureCompetition.BinaryMode
