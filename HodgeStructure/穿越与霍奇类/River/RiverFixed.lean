import RiverSplit
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Ring.Parity

namespace FieldShape
open Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def rim (t : Box ι) : Box ι := t + tᵀ - 1 - 1
def skew (t : Box ι) : Box ι := t*t - tᵀ*tᵀ

omit [Fintype ι] in
theorem rim_sym (t : Box ι) : (rim t)ᵀ = rim t := by simp [rim,add_comm]
omit [DecidableEq ι] in
theorem skew_neg (t : Box ι) : (skew t)ᵀ = -skew t := by simp [skew]

theorem rim_comm {t : Box ι} (hl : tᵀ*t = 1) (hr : t*tᵀ = 1) :
    rim t * skew t = skew t * rim t := by
  have ht : Commute t tᵀ := hr.trans hl.symm
  have hj : Commute (rim t) t := (((Commute.refl _).add_left ht.symm).sub_left
    (Commute.one_left _)).sub_left (Commute.one_left _)
  have hk : Commute (rim t) tᵀ := ((ht.add_left (Commute.refl _)).sub_left
    (Commute.one_left _)).sub_left (Commute.one_left _)
  exact ((hj.mul_right hj).sub_right (hk.mul_right hk)).eq

theorem fixed_left {t b : Box ι} (hl : tᵀ*t = 1) (h : rim t * b = 0) : t*b=b := by
  have hm : (t-1)ᵀ*(t-1) = -rim t := by
    rw [transpose_sub,transpose_one,sub_mul,mul_sub,hl]
    unfold rim
    noncomm_ring
  have hh : ((t-1)*b)ᵀ*((t-1)*b) = 0 := by
    rw [transpose_mul,mul_assoc,←mul_assoc (t-1)ᵀ,hm,neg_mul,h,neg_zero,mul_zero]
  have hh' := square_zero (show trace (((t-1)*b)ᵀ*((t-1)*b)) = 0 by rw [hh,trace_zero])
  rwa [sub_mul,one_mul,sub_eq_zero] at hh'

theorem skew_left {t b : Box ι} (hl : tᵀ*t = 1) (h : rim t * b = 0) : skew t*b=0 := by
  have he := fixed_left hl h
  have hu : tᵀ*b=b := by
    calc
      _ = tᵀ*(t*b) := by rw [he]
      _ = b := by rw [←mul_assoc,hl,one_mul]
  rw [skew,sub_mul,mul_assoc,mul_assoc,hu,hu,he,he,sub_self]

end
end FieldShape
