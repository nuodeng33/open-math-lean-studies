import FirstPeakOcticRankHPRows
import FirstPeakOcticRankHPTable4
import FirstPeakOcticRankHPTable11
import FirstPeakOcticRankHPTable17
import FirstPeakOcticRankHPTable18
import FirstPeakOcticRankHPTable19
import FirstPeakOcticRankHPTable21
import FirstPeakOcticRankHPTable22
import FirstPeakOcticRankHPTable23
import FirstPeakOcticRankHPTable24
import FirstPeakOcticRankHPTable5

/-! Exact integer convolution in the s direction. The identity is split only by the power of the half-difference. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 72000000
set_option maxRecDepth 92000

variable {K : Type} [Field K]

def ws2 : List (IP × IP) := [(ps2d0,q2d2),(ps7d0,q7d2),(ps11d1,q11d1),(ps12d1,q12d1),(ps13d0,q13d2),(ps14d0,q14d2),(ps15d0,q15d2),(ps16d0,q16d2),(ps17d0,q17d2)]

theorem valid_s2 : admissible ws2=true := by
  simp only [ws2,admissible,ok_ps2d0,ok_q2d2,ok_ps7d0,ok_q7d2,ok_ps11d1,ok_q11d1,ok_ps12d1,ok_q12d1,ok_ps13d0,ok_q13d2,ok_ps14d0,ok_q14d2,ok_ps15d0,ok_q15d2,ok_ps16d0,ok_q16d2,ok_ps17d0,ok_q17d2,Bool.true_and]

theorem check_s2 : collect 8 (blocks ws2)=[] := by decide +kernel

theorem identity_s2 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q2d2+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q7d2+
    (-3*g*x)*Integer.read (place x t c r g) q11d1+
    (30*g*x)*Integer.read (place x t c r g) q12d1+
    (54*r)*Integer.read (place x t c r g) q13d2+
    (12+6*c)*Integer.read (place x t c r g) q14d2+
    (576-72*c-36*g-72*r-36*g*t)*Integer.read (place x t c r g) q15d2+
    (-9-36*c-54*t-27*t^2)*Integer.read (place x t c r g) q16d2+
    (-354+120*c+28*g+36*r+612*t-8*c*g-36*g*t-24*r*t-54*t^2)*Integer.read (place x t c r g) q17d2=0 := by
  have v := exact_zero (place x t c r g) valid_s2 check_s2
  simp only [ws2,pairing,read_ps2d0,read_ps7d0,read_ps11d1,read_ps12d1,read_ps13d0,read_ps14d0,read_ps15d0,read_ps16d0,read_ps17d0,add_zero] at v
  linear_combination v

def ws3 : List (IP × IP) := [(ps2d0,q2d3),(ps7d0,q7d3),(ps11d1,q11d2),(ps12d1,q12d2),(ps13d0,q13d3),(ps14d0,q14d3),(ps15d0,q15d3),(ps16d0,q16d3),(ps17d0,q17d3)]

theorem valid_s3 : admissible ws3=true := by
  simp only [ws3,admissible,ok_ps2d0,ok_q2d3,ok_ps7d0,ok_q7d3,ok_ps11d1,ok_q11d2,ok_ps12d1,ok_q12d2,ok_ps13d0,ok_q13d3,ok_ps14d0,ok_q14d3,ok_ps15d0,ok_q15d3,ok_ps16d0,ok_q16d3,ok_ps17d0,ok_q17d3,Bool.true_and]

theorem check_s3 : collect 8 (blocks ws3)=[] := by decide +kernel

theorem identity_s3 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q2d3+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q7d3+
    (-3*g*x)*Integer.read (place x t c r g) q11d2+
    (30*g*x)*Integer.read (place x t c r g) q12d2+
    (54*r)*Integer.read (place x t c r g) q13d3+
    (12+6*c)*Integer.read (place x t c r g) q14d3+
    (576-72*c-36*g-72*r-36*g*t)*Integer.read (place x t c r g) q15d3+
    (-9-36*c-54*t-27*t^2)*Integer.read (place x t c r g) q16d3+
    (-354+120*c+28*g+36*r+612*t-8*c*g-36*g*t-24*r*t-54*t^2)*Integer.read (place x t c r g) q17d3=0 := by
  have v := exact_zero (place x t c r g) valid_s3 check_s3
  simp only [ws3,pairing,read_ps2d0,read_ps7d0,read_ps11d1,read_ps12d1,read_ps13d0,read_ps14d0,read_ps15d0,read_ps16d0,read_ps17d0,add_zero] at v
  linear_combination v

def ws4 : List (IP × IP) := [(ps2d0,q2d4),(ps7d0,q7d4),(ps11d1,q11d3),(ps12d1,q12d3),(ps13d0,q13d4),(ps14d0,q14d4),(ps15d0,q15d4),(ps16d0,q16d4),(ps17d0,q17d4)]

theorem valid_s4 : admissible ws4=true := by
  simp only [ws4,admissible,ok_ps2d0,ok_q2d4,ok_ps7d0,ok_q7d4,ok_ps11d1,ok_q11d3,ok_ps12d1,ok_q12d3,ok_ps13d0,ok_q13d4,ok_ps14d0,ok_q14d4,ok_ps15d0,ok_q15d4,ok_ps16d0,ok_q16d4,ok_ps17d0,ok_q17d4,Bool.true_and]

theorem check_s4 : collect 8 (blocks ws4)=[] := by decide +kernel

theorem identity_s4 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q2d4+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q7d4+
    (-3*g*x)*Integer.read (place x t c r g) q11d3+
    (30*g*x)*Integer.read (place x t c r g) q12d3+
    (54*r)*Integer.read (place x t c r g) q13d4+
    (12+6*c)*Integer.read (place x t c r g) q14d4+
    (576-72*c-36*g-72*r-36*g*t)*Integer.read (place x t c r g) q15d4+
    (-9-36*c-54*t-27*t^2)*Integer.read (place x t c r g) q16d4+
    (-354+120*c+28*g+36*r+612*t-8*c*g-36*g*t-24*r*t-54*t^2)*Integer.read (place x t c r g) q17d4=0 := by
  have v := exact_zero (place x t c r g) valid_s4 check_s4
  simp only [ws4,pairing,read_ps2d0,read_ps7d0,read_ps11d1,read_ps12d1,read_ps13d0,read_ps14d0,read_ps15d0,read_ps16d0,read_ps17d0,add_zero] at v
  linear_combination v

#print axioms check_s2
#print axioms identity_s2
#print axioms check_s3
#print axioms identity_s3
#print axioms check_s4
#print axioms identity_s4
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
