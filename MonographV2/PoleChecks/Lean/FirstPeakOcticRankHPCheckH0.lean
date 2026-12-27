import FirstPeakOcticRankHPRows
import FirstPeakOcticRankHPTable5
import FirstPeakOcticRankHPTable11
import FirstPeakOcticRankHPTable13
import FirstPeakOcticRankHPTable18
import FirstPeakOcticRankHPTable19
import FirstPeakOcticRankHPTable22
import FirstPeakOcticRankHPTable24

/-! Exact integer convolution in the h direction. The identity is split only by the power of the half-difference. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 72000000
set_option maxRecDepth 92000

variable {K : Type} [Field K]

def wh0 : List (IP × IP) := [(ph3d0,q3d0),(ph8d0,q8d0),(ph10d0,q10d0),(ph12d0,q12d0),(ph13d0,q13d0),(ph15d0,q15d0),(ph17d0,q17d0)]

theorem valid_h0 : admissible wh0=true := by
  simp only [wh0,admissible,ok_ph3d0,ok_q3d0,ok_ph8d0,ok_q8d0,ok_ph10d0,ok_q10d0,ok_ph12d0,ok_q12d0,ok_ph13d0,ok_q13d0,ok_ph15d0,ok_q15d0,ok_ph17d0,ok_q17d0,Bool.true_and]

theorem check_h0 : collect 8 (blocks wh0)=[] := by decide +kernel

theorem identity_h0 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q3d0+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q8d0+
    (-6)*Integer.read (place x t c r g) q10d0+
    (-240+22*g)*Integer.read (place x t c r g) q12d0+
    (-18+27*t)*Integer.read (place x t c r g) q13d0+
    (6+18*c+24*t+18*t^2)*Integer.read (place x t c r g) q15d0+
    (-2-10*c-20*t+12*c*t+24*t^2+2*t^3)*Integer.read (place x t c r g) q17d0=0 := by
  have v := exact_zero (place x t c r g) valid_h0 check_h0
  simp only [wh0,pairing,read_ph3d0,read_ph8d0,read_ph10d0,read_ph12d0,read_ph13d0,read_ph15d0,read_ph17d0,add_zero] at v
  linear_combination v

#print axioms check_h0
#print axioms identity_h0
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
