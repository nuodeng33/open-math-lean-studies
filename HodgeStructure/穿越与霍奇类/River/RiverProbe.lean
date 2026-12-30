import RiverOrder

namespace FieldShape
open Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def rowWeight (p : ℚ) (t : Box ι) : Box ι := p • (p • (1:Box ι) + skew t)
def leg (p s : ℚ) (t : Box ι) : Box ι := rim t + s • rowWeight p t

def allowed (p s : ℚ) (t u v w : Box ι) : Prop :=
  leg p s t * (u-w) + rowWeight p t * (v-w) = 0

theorem reverse_weight (p : ℚ) (t : Box ι) :
    rowWeight p tᵀ = p • (p • (1:Box ι) - skew t) := by
  simp [rowWeight,skew,sub_eq_add_neg,add_comm]

theorem test_source (p s : ℚ) {t : Box ι} (hl : tᵀ*t=1) (hr : t*tᵀ=1) :
    allowed p s t (rowWeight p t) (-(leg p s t)) 0 := by
  have hc : rim t*rowWeight p t=rowWeight p t*rim t := by
    simp only [rowWeight,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,
      one_mul,rim_comm hl hr]
  unfold allowed leg
  rw [sub_zero,sub_zero,mul_neg,add_mul,mul_add,hc,smul_mul_assoc,mul_smul_comm,
    add_neg_cancel]

theorem test_target {p : ℚ} (hp : p ≠ 0) (s : ℚ) (t c : Box ι) :
    allowed p s tᵀ (c*rowWeight p t) (c*(-leg p s t)) 0 ↔ graphMatch p t c := by
  have hh : rim tᵀ=rim t := by simp [rim,add_comm]
  unfold allowed leg
  rw [sub_zero,sub_zero,hh,add_mul,mul_neg,mul_neg,smul_mul_assoc,mul_add,mul_add,
    mul_smul_comm,mul_smul_comm,←mul_assoc _ c (rowWeight p t),←mul_assoc (rowWeight p tᵀ) c (rim t)]
  rw [add_neg_eq_zero,add_left_inj]
  rw [reverse_weight,rowWeight,mul_smul_comm,smul_mul_assoc,smul_mul_assoc]
  exact smul_right_injective _ hp |>.eq_iff

end
end FieldShape
