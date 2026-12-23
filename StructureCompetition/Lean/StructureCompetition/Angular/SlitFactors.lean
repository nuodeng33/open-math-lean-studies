module

public import StructureCompetition.Angular.Factors

/-! Reference factors of the same orientation provide a single logarithm chart on the whole input circle. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

variable {a b z : ℂ}

def orientation (a : ℂ) : ℤ := if 0<a.im then 1 else -1
def reference (a : ℂ) := (orientation a : ℂ)*Complex.I
def basePhase (a : ℂ) (t : ℝ) := (orientation a : ℝ)*(t-π/2)

theorem orientation_sign (a : ℂ) : orientation a=1 ∨ orientation a= -1 := by
  unfold orientation
  split <;> simp

theorem same_orientation (ha : a.im≠0) : 0<a.im*(reference a).im := by
  unfold reference orientation
  split
  · simpa
  simp only [Int.cast_neg,Int.cast_one,neg_mul,one_mul,Complex.neg_im,Complex.I_im,mul_neg,mul_one,
    neg_pos]
  exact lt_of_le_of_ne (le_of_not_gt (by assumption)) ha

theorem reference_ray (a : ℂ) (t : ℝ) :
    factor (reference a) (ray t)=ray (basePhase a t) := by
  apply Complex.ext
  · rw [factor_real,ray_re,ray_im,ray_re]
    rcases orientation_sign a with h|h <;>
      simp [reference,basePhase,h,Real.cos_sub_pi_div_two,Real.cos_pi_div_two_sub]
  rw [factor_imag,ray_re,ray_im]
  rcases orientation_sign a with h|h <;>
    simp [reference,basePhase,h,Real.sin_sub_pi_div_two,Real.sin_pi_div_two_sub]

theorem factor_slit (hs : 0<a.im*b.im) (hz : z≠0) :
    factor a z/factor b z∈Complex.slitPlane := by
  have hb : b.im≠0 := right_ne_zero_of_mul hs.ne'
  have hn := factor_ne hb hz
  rw [Complex.mem_slitPlane_iff]
  by_cases he : (factor a z/factor b z).im=0
  · left
    by_cases hu : z.re=0
    · have hh : factor a z=factor b z := by simp [factor,hu]
      rw [hh,div_self hn,Complex.one_re]
      exact zero_lt_one
    let k := (factor a z/factor b z).re
    have hk : (k:ℂ)=factor a z/factor b z := by
      simpa [he] using Complex.re_add_im (factor a z/factor b z)
    have hh : (k:ℂ)*factor b z=factor a z := by rw [hk,div_mul_cancel₀ _ hn]
    have hi := congrArg Complex.im hh
    rw [Complex.im_ofReal_mul,factor_imag,factor_imag] at hi
    have hc : a.im=k*b.im := mul_left_cancel₀ hu (by linarith only [hi])
    rw [hc,mul_assoc] at hs
    exact pos_of_mul_pos_left hs (mul_self_nonneg _)
  exact Or.inr he

end
end StructureCompetition.Angular
