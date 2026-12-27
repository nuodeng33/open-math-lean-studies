import FirstPeakOcticRankHPRows
import FirstPeakOcticRankHPTable3
import FirstPeakOcticRankHPTable10
import FirstPeakOcticRankHPTable15
import FirstPeakOcticRankHPTable17
import FirstPeakOcticRankHPTable16
import FirstPeakOcticRankHPTable18
import FirstPeakOcticRankHPTable19
import FirstPeakOcticRankHPTable21
import FirstPeakOcticRankHPTable22
import FirstPeakOcticRankHPTable23
import FirstPeakOcticRankHPTable24

/-! Exact integer convolution in the f direction. The identity is split only by the power of the half-difference. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 72000000
set_option maxRecDepth 92000

variable {K : Type} [Field K]

def wf2 : List (IP × IP) := [(pf1d0,q1d2),(pf6d0,q6d2),(pf10d0,q10d2),(pf11d0,q11d2),(pf11d1,q11d1),(pf11d2,q11d0),(pf12d0,q12d2),(pf12d1,q12d1),(pf12d2,q12d0),(pf13d0,q13d2),(pf14d0,q14d2),(pf15d0,q15d2),(pf16d0,q16d2),(pf17d0,q17d2)]

theorem valid_f2 : admissible wf2=true := by
  simp only [wf2,admissible,ok_pf1d0,ok_q1d2,ok_pf6d0,ok_q6d2,ok_pf10d0,ok_q10d2,ok_pf11d0,ok_q11d2,ok_pf11d1,ok_q11d1,ok_pf11d2,ok_q11d0,ok_pf12d0,ok_q12d2,ok_pf12d1,ok_q12d1,ok_pf12d2,ok_q12d0,ok_pf13d0,ok_q13d2,ok_pf14d0,ok_q14d2,ok_pf15d0,ok_q15d2,ok_pf16d0,ok_q16d2,ok_pf17d0,ok_q17d2,Bool.true_and]

theorem check_f2 : collect 8 (blocks wf2)=[] := by decide +kernel

theorem identity_f2 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q1d2+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q6d2+
    (4*g)*Integer.read (place x t c r g) q10d2+
    (120)*Integer.read (place x t c r g) q11d2+
    (180*x+3*r*x)*Integer.read (place x t c r g) q11d1+
    (120*x^2)*Integer.read (place x t c r g) q11d0+
    (720-240*g+12*g^2)*Integer.read (place x t c r g) q12d2+
    (1080*x-240*g*x+18*r*x+8*g^2*x)*Integer.read (place x t c r g) q12d1+
    (720*x^2-80*g*x^2)*Integer.read (place x t c r g) q12d0+
    (360-18*g-18*g*t)*Integer.read (place x t c r g) q13d2+
    (7-6*t-3*t^2)*Integer.read (place x t c r g) q14d2+
    (252-16*g-36*r+504*t-12*c*g-72*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q15d2+
    (-6-18*c-24*t-18*c*t-54*t^2)*Integer.read (place x t c r g) q16d2+
    (-252+204*c+20*g+28*r+672*t-12*c*g-8*c*r-36*c*t-36*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q17d2=0 := by
  have v := exact_zero (place x t c r g) valid_f2 check_f2
  simp only [wf2,pairing,read_pf1d0,read_pf6d0,read_pf10d0,read_pf11d0,read_pf11d1,read_pf11d2,read_pf12d0,read_pf12d1,read_pf12d2,read_pf13d0,read_pf14d0,read_pf15d0,read_pf16d0,read_pf17d0,add_zero] at v
  linear_combination v

#print axioms check_f2
#print axioms identity_f2
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
