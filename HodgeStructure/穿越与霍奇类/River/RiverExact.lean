import RiverTurn

namespace FieldShape
open Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def graphMatch (p : ℚ) (t c : Box ι) : Prop :=
  rim t*c*(p • (1:Box ι) + skew t) = (p • (1:Box ι) - skew t)*c*rim t

theorem detect_spin {t c : Box ι} {n : ℕ}
    (hl : tᵀ*t=1) (hr : t*tᵀ=1) (hn : Odd n) (ht : t^n=1)
    {p : ℚ} (hp : p ≠ 0) (h : graphMatch p t c) : c*t=tᵀ*c := by
  unfold graphMatch at h
  rw [mul_add,mul_smul_comm,mul_one,sub_mul,smul_mul_assoc,one_mul,
    sub_mul,smul_mul_assoc,mul_assoc (skew t)] at h
  have hq : p • (rim t*c - c*rim t) + rim t*c*skew t + skew t*(c*rim t) = 0 := by
    rw [smul_sub]
    calc
      _ = p • (rim t*c) + rim t*c*skew t - (p • (c*rim t) - skew t*(c*rim t)) := by abel
      _ = 0 := sub_eq_zero.mpr h
  have he := invariant_split c (rim_sym t) (skew_neg t) (rim_comm hl hr)
    (rim_sym t) (skew_neg t) (rim_comm hl hr) p hp hq
  exact resolve_step hl hr hn ht he.1 (skew_swap hl hr he.1 he.2)

theorem converse_spin {t c : Box ι} (hl : tᵀ*t=1) (hr : t*tᵀ=1)
    (h : c*t=tᵀ*c) (p : ℚ) : graphMatch p t c := by
  have hj : t*c = c*tᵀ := by
    calc
      _ = t*c*(t*tᵀ) := by rw [hr,mul_one]
      _ = t*(c*t)*tᵀ := by simp only [mul_assoc]
      _ = _ := by rw [h,←mul_assoc,hr,one_mul]
  have hf : rim t*c=c*rim t := by
    rw [rim,sub_mul,sub_mul,add_mul,hj,←h,mul_sub,mul_sub,mul_add,one_mul,mul_one,add_comm (c*tᵀ)]
  have hd : c*skew t = -(skew t*c) := by
    rw [skew,mul_sub,←mul_assoc,h,mul_assoc,h,←mul_assoc c,hj.symm,mul_assoc,hj.symm,
      sub_mul,mul_assoc,mul_assoc,neg_sub]
  unfold graphMatch
  rw [mul_add,mul_smul_comm,mul_one,sub_mul,smul_mul_assoc,one_mul,sub_mul,smul_mul_assoc,
    mul_assoc (skew t),hf,←mul_assoc (skew t),mul_assoc c, rim_comm hl hr,
    ←mul_assoc c,hd,neg_mul,sub_eq_add_neg]

end
end FieldShape
