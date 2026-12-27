import FirstPeakOcticRankHQRows
import FirstPeakOcticRankHQTable0
import FirstPeakOcticRankHQTable1
import FirstPeakOcticRankHQTable3
import FirstPeakOcticRankHQTable4
import FirstPeakOcticRankHQTable5

/-! Exact integer convolution in the s direction. The identity is split only by the power of the half-difference. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HQ
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 72000000
set_option maxRecDepth 92000

variable {K : Type} [Field K]

def ws0 : List (IP × IP) := [(ps2d0,q2d0),(ps7d0,q7d0),(ps13d0,q13d0),(ps14d0,q14d0),(ps15d0,q15d0),(ps16d0,q16d0),(ps17d0,q17d0)]

theorem valid_s0 : admissible ws0=true := by
  simp only [ws0,admissible,ok_ps2d0,ok_q2d0,ok_ps7d0,ok_q7d0,ok_ps13d0,ok_q13d0,ok_ps14d0,ok_q14d0,ok_ps15d0,ok_q15d0,ok_ps16d0,ok_q16d0,ok_ps17d0,ok_q17d0,Bool.true_and]

theorem check_s0 : collect 8 (blocks ws0)=[] := by decide +kernel

theorem identity_s0 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q2d0+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q7d0+
    (6*r)*Integer.read (place x t c r g) q13d0+
    (12+6*c)*Integer.read (place x t c r g) q14d0+
    (576-72*c-36*g-72*r-36*g*t)*Integer.read (place x t c r g) q15d0+
    (-3-12*c-18*t-9*t^2)*Integer.read (place x t c r g) q16d0+
    (-354+120*c+28*g+36*r+612*t-8*c*g-36*g*t-24*r*t-54*t^2)*Integer.read (place x t c r g) q17d0=0 := by
  have v := exact_zero (place x t c r g) valid_s0 check_s0
  simp only [ws0,pairing,read_ps2d0,read_ps7d0,read_ps13d0,read_ps14d0,read_ps15d0,read_ps16d0,read_ps17d0,add_zero] at v
  linear_combination v

def ws1 : List (IP × IP) := [(ps2d0,q2d1),(ps7d0,q7d1),(ps11d1,q11d0),(ps12d1,q12d0),(ps13d0,q13d1),(ps14d0,q14d1),(ps15d0,q15d1),(ps16d0,q16d1),(ps17d0,q17d1)]

theorem valid_s1 : admissible ws1=true := by
  simp only [ws1,admissible,ok_ps2d0,ok_q2d1,ok_ps7d0,ok_q7d1,ok_ps11d1,ok_q11d0,ok_ps12d1,ok_q12d0,ok_ps13d0,ok_q13d1,ok_ps14d0,ok_q14d1,ok_ps15d0,ok_q15d1,ok_ps16d0,ok_q16d1,ok_ps17d0,ok_q17d1,Bool.true_and]

theorem check_s1 : collect 8 (blocks ws1)=[] := by decide +kernel

theorem identity_s1 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q2d1+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q7d1+
    (-3*g*x)*Integer.read (place x t c r g) q11d0+
    (30*g*x)*Integer.read (place x t c r g) q12d0+
    (6*r)*Integer.read (place x t c r g) q13d1+
    (12+6*c)*Integer.read (place x t c r g) q14d1+
    (576-72*c-36*g-72*r-36*g*t)*Integer.read (place x t c r g) q15d1+
    (-3-12*c-18*t-9*t^2)*Integer.read (place x t c r g) q16d1+
    (-354+120*c+28*g+36*r+612*t-8*c*g-36*g*t-24*r*t-54*t^2)*Integer.read (place x t c r g) q17d1=0 := by
  have v := exact_zero (place x t c r g) valid_s1 check_s1
  simp only [ws1,pairing,read_ps2d0,read_ps7d0,read_ps11d1,read_ps12d1,read_ps13d0,read_ps14d0,read_ps15d0,read_ps16d0,read_ps17d0,add_zero] at v
  linear_combination v

def ws2 : List (IP × IP) := [(ps2d0,q2d2),(ps7d0,q7d2),(ps11d1,q11d1),(ps12d1,q12d1),(ps13d0,q13d2),(ps14d0,q14d2),(ps15d0,q15d2),(ps16d0,q16d2),(ps17d0,q17d2)]

theorem valid_s2 : admissible ws2=true := by
  simp only [ws2,admissible,ok_ps2d0,ok_q2d2,ok_ps7d0,ok_q7d2,ok_ps11d1,ok_q11d1,ok_ps12d1,ok_q12d1,ok_ps13d0,ok_q13d2,ok_ps14d0,ok_q14d2,ok_ps15d0,ok_q15d2,ok_ps16d0,ok_q16d2,ok_ps17d0,ok_q17d2,Bool.true_and]

theorem check_s2 : collect 8 (blocks ws2)=[] := by decide +kernel

theorem identity_s2 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q2d2+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q7d2+
    (-3*g*x)*Integer.read (place x t c r g) q11d1+
    (30*g*x)*Integer.read (place x t c r g) q12d1+
    (6*r)*Integer.read (place x t c r g) q13d2+
    (12+6*c)*Integer.read (place x t c r g) q14d2+
    (576-72*c-36*g-72*r-36*g*t)*Integer.read (place x t c r g) q15d2+
    (-3-12*c-18*t-9*t^2)*Integer.read (place x t c r g) q16d2+
    (-354+120*c+28*g+36*r+612*t-8*c*g-36*g*t-24*r*t-54*t^2)*Integer.read (place x t c r g) q17d2=0 := by
  have v := exact_zero (place x t c r g) valid_s2 check_s2
  simp only [ws2,pairing,read_ps2d0,read_ps7d0,read_ps11d1,read_ps12d1,read_ps13d0,read_ps14d0,read_ps15d0,read_ps16d0,read_ps17d0,add_zero] at v
  linear_combination v

#print axioms check_s0
#print axioms identity_s0
#print axioms check_s1
#print axioms identity_s1
#print axioms check_s2
#print axioms identity_s2
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HQ
