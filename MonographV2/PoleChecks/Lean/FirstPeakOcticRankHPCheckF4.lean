import FirstPeakOcticRankHPRows
import FirstPeakOcticRankHPTable3
import FirstPeakOcticRankHPTable16
import FirstPeakOcticRankHPTable17
import FirstPeakOcticRankHPTable18
import FirstPeakOcticRankHPTable20
import FirstPeakOcticRankHPTable21
import FirstPeakOcticRankHPTable23
import FirstPeakOcticRankHPTable24
import FirstPeakOcticRankHPTable25

/-! Exact integer convolution in the f direction. The identity is split only by the power of the half-difference. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 72000000
set_option maxRecDepth 92000

variable {K : Type} [Field K]

def wf6 : List (IP × IP) := [(pf1d0,q1d6),(pf10d0,q10d6),(pf11d2,q11d4),(pf11d3,q11d3),(pf12d2,q12d4),(pf12d3,q12d3),(pf13d0,q13d6),(pf14d0,q14d6),(pf15d0,q15d6),(pf16d0,q16d6),(pf17d0,q17d6)]

theorem valid_f6 : admissible wf6=true := by
  simp only [wf6,admissible,ok_pf1d0,ok_q1d6,ok_pf10d0,ok_q10d6,ok_pf11d2,ok_q11d4,ok_pf11d3,ok_q11d3,ok_pf12d2,ok_q12d4,ok_pf12d3,ok_q12d3,ok_pf13d0,ok_q13d6,ok_pf14d0,ok_q14d6,ok_pf15d0,ok_q15d6,ok_pf16d0,ok_q16d6,ok_pf17d0,ok_q17d6,Bool.true_and]

theorem check_f6 : collect 8 (blocks wf6)=[] := by decide +kernel

theorem identity_f6 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q1d6+
    (4*g)*Integer.read (place x t c r g) q10d6+
    (120*x^2)*Integer.read (place x t c r g) q11d4+
    (24*x^3)*Integer.read (place x t c r g) q11d3+
    (720*x^2-80*g*x^2)*Integer.read (place x t c r g) q12d4+
    (144*x^3)*Integer.read (place x t c r g) q12d3+
    (360-18*g-18*g*t)*Integer.read (place x t c r g) q13d6+
    (7-6*t-3*t^2)*Integer.read (place x t c r g) q14d6+
    (252-16*g-36*r+504*t-12*c*g-72*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q15d6+
    (-6-18*c-24*t-18*c*t-54*t^2)*Integer.read (place x t c r g) q16d6+
    (-252+204*c+20*g+28*r+672*t-12*c*g-8*c*r-36*c*t-36*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q17d6=0 := by
  have v := exact_zero (place x t c r g) valid_f6 check_f6
  simp only [wf6,pairing,read_pf1d0,read_pf10d0,read_pf11d2,read_pf11d3,read_pf12d2,read_pf12d3,read_pf13d0,read_pf14d0,read_pf15d0,read_pf16d0,read_pf17d0,add_zero] at v
  linear_combination v

def wf7 : List (IP × IP) := [(pf1d0,q1d7),(pf11d3,q11d4),(pf12d3,q12d4),(pf13d0,q13d7),(pf14d0,q14d7),(pf15d0,q15d7),(pf16d0,q16d7),(pf17d0,q17d7)]

theorem valid_f7 : admissible wf7=true := by
  simp only [wf7,admissible,ok_pf1d0,ok_q1d7,ok_pf11d3,ok_q11d4,ok_pf12d3,ok_q12d4,ok_pf13d0,ok_q13d7,ok_pf14d0,ok_q14d7,ok_pf15d0,ok_q15d7,ok_pf16d0,ok_q16d7,ok_pf17d0,ok_q17d7,Bool.true_and]

theorem check_f7 : collect 8 (blocks wf7)=[] := by decide +kernel

theorem identity_f7 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q1d7+
    (24*x^3)*Integer.read (place x t c r g) q11d4+
    (144*x^3)*Integer.read (place x t c r g) q12d4+
    (360-18*g-18*g*t)*Integer.read (place x t c r g) q13d7+
    (7-6*t-3*t^2)*Integer.read (place x t c r g) q14d7+
    (252-16*g-36*r+504*t-12*c*g-72*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q15d7+
    (-6-18*c-24*t-18*c*t-54*t^2)*Integer.read (place x t c r g) q16d7+
    (-252+204*c+20*g+28*r+672*t-12*c*g-8*c*r-36*c*t-36*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q17d7=0 := by
  have v := exact_zero (place x t c r g) valid_f7 check_f7
  simp only [wf7,pairing,read_pf1d0,read_pf11d3,read_pf12d3,read_pf13d0,read_pf14d0,read_pf15d0,read_pf16d0,read_pf17d0,add_zero] at v
  linear_combination v

#print axioms check_f6
#print axioms identity_f6
#print axioms check_f7
#print axioms identity_f7
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
