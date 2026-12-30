import KSFinalFrequency

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


def byAd (W : QMat) : Module.End ℚ QMat :=
  LinearMap.mulLeft ℚ W - LinearMap.mulRight ℚ W

def oscillate (W : QMat) : Module.End ℚ QMat := (-1/4:ℚ) • (byAd W * byAd W)

theorem osc_val (W z : QMat) :
    oscillate W z = (-1/4:ℚ) • br W (br W z) := by
  rw [oscillate,LinearMap.smul_apply,mul_apply_eq_comp]
  rfl

theorem ad_pull (W g z : QMat) (h : W*g=g*W) :
    br W (g*z)=g*br W z := by
  rw [br,br,← mul_assoc W,h,mul_assoc,mul_assoc,mul_sub]

theorem osc_pull (W g z : QMat) (h : W*g=g*W) :
    oscillate W (g*z)=g*oscillate W z := by
  rw [osc_val,osc_val,ad_pull _ _ _ h,ad_pull _ _ _ h,mul_smul_comm]

theorem osc_block (W g z : QMat)
    (hg : W*g=g*W) (hz : br W z = (2:ℚ) • (g*z)) :
    oscillate W z = -(g*g*z) := by
  rw [osc_val,hz,br, mul_smul_comm,smul_mul_assoc,← smul_sub,← show br W (g*z) = W*(g*z) - (g*z)*W from rfl,ad_pull _ _ _ hg,hz,
      mul_smul_comm,← mul_assoc,smul_smul,smul_smul]
  norm_num

theorem osc_pair (W a b z : QMat) (r s : ℚ)
    (ha : a*a=(-r) • (1:QMat)) (hb : b*b=(-s) • (1:QMat))
    (hab : a*b=b*a) (hwa : W*a=a*W) (hwb : W*b=b*W)
    (hz : br W z=(2:ℚ) • ((a+b)*z)) :
    Frequency.offset (oscillate W) (r+s) z = (-2:ℚ) • ((a*b)*z) ∧
    Frequency.offset (oscillate W) (r+s) (Frequency.offset (oscillate W) (r+s) z) =
      (4*r*s) • z := by
  have hw : W*(a+b)=(a+b)*W := by rw [mul_add,add_mul,hwa,hwb]
  have h1 : Frequency.offset (oscillate W) (r+s) z = (-2:ℚ) • ((a*b)*z) := by
    rw [Frequency.offset_val,osc_block _ _ _ hw hz]
    simp only [add_mul,mul_add,ha,hb,← hab,smul_mul_assoc,one_mul]
    module
  have hm : W*(a*b)=a*b*W := by rw [← mul_assoc,hwa,mul_assoc,hwb,mul_assoc]
  have hh : a*b*(a*b) = (r*s) • (1:QMat) := by
    rw [mul_assoc a b,← mul_assoc b a,← hab,← mul_assoc a,← mul_assoc a,
      ha,smul_mul_assoc,one_mul,smul_mul_assoc,hb,smul_smul,neg_mul_neg]
  refine ⟨h1,?_⟩
  rw [h1,map_smul,Frequency.offset_val,osc_pull _ _ _ hm,← mul_smul_comm,← mul_sub,
      ← Frequency.offset_val,h1,mul_smul_comm,← mul_assoc,hh,smul_mul_assoc,one_mul]
  module

end Quartic
end
end KSFinal
