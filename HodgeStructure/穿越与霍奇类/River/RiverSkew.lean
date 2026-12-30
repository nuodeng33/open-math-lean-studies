import RiverFixed

namespace FieldShape
open Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem skew_right {t b : Box ι} (hl : tᵀ*t = 1) (h : b*rim t = 0) : b*skew t=0 := by
  have hh := congrArg Matrix.transpose h
  rw [transpose_mul,rim_sym,transpose_zero] at hh
  have hj := congrArg Matrix.transpose (skew_left hl hh)
  rwa [transpose_mul,transpose_transpose,skew_neg,mul_neg,transpose_zero,neg_eq_zero] at hj

omit [DecidableEq ι] in
theorem split_zero {x c d : Box ι} (hd : dᵀ = -d)
    (h : x = c*d + d*c) (hu : d*x=0) (hv : x*d=0) : x=0 := by
  have ha := congrArg Matrix.transpose hu
  have hb := congrArg Matrix.transpose hv
  rw [transpose_mul,hd,mul_neg,transpose_zero,neg_eq_zero] at ha
  rw [transpose_mul,hd,neg_mul,transpose_zero,neg_eq_zero] at hb
  apply square_zero
  calc
    trace (xᵀ*x) = trace (xᵀ*(c*d + d*c)) := by rw [←h]
    _ = 0 := by
      rw [mul_add,trace_add,←mul_assoc,trace_mul_comm _ d,←mul_assoc,hb,zero_mul,
        ←mul_assoc,ha,zero_mul,trace_zero,zero_add]

theorem skew_swap {t c : Box ι} (hl : tᵀ*t=1) (hr : t*tᵀ=1)
    (hc : rim t*c = c*rim t) (he : rim t*c*skew t = -(skew t*(c*rim t))) :
    c*skew t = -(skew t*c) := by
  have hm := rim_comm hl hr
  have hu : rim t*(c*skew t+skew t*c) = 0 := by
    rw [mul_add,←mul_assoc,he,←mul_assoc (rim t) (skew t) c,hm,mul_assoc,hc,neg_add_cancel]
  have hv : (c*skew t+skew t*c)*rim t = 0 := by
    rw [add_mul,mul_assoc,←hm,←mul_assoc,←hc,he,mul_assoc,neg_add_cancel]
  exact eq_neg_of_add_eq_zero_left (split_zero (skew_neg t) rfl (skew_left hl hu) (skew_right hl hv))

end
end FieldShape
