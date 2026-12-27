import FirstPeakOcticRankHPRows
import FirstPeakOcticRankHPTable5
import FirstPeakOcticRankHPTable11
import FirstPeakOcticRankHPTable17
import FirstPeakOcticRankHPTable18
import FirstPeakOcticRankHPTable20
import FirstPeakOcticRankHPTable21
import FirstPeakOcticRankHPTable22
import FirstPeakOcticRankHPTable24
import FirstPeakOcticRankHPTable25
import FirstPeakOcticRankHPTable23

/-! Exact integer convolution in the s direction. The identity is split only by the power of the half-difference. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 72000000
set_option maxRecDepth 92000

variable {K : Type} [Field K]

def ws5 : List (IP × IP) := [(ps2d0,q2d5),(ps7d0,q7d5),(ps11d1,q11d4),(ps12d1,q12d4),(ps13d0,q13d5),(ps14d0,q14d5),(ps15d0,q15d5),(ps16d0,q16d5),(ps17d0,q17d5)]

theorem valid_s5 : admissible ws5=true := by
  simp only [ws5,admissible,ok_ps2d0,ok_q2d5,ok_ps7d0,ok_q7d5,ok_ps11d1,ok_q11d4,ok_ps12d1,ok_q12d4,ok_ps13d0,ok_q13d5,ok_ps14d0,ok_q14d5,ok_ps15d0,ok_q15d5,ok_ps16d0,ok_q16d5,ok_ps17d0,ok_q17d5,Bool.true_and]

theorem check_s5 : collect 8 (blocks ws5)=[] := by decide +kernel

theorem identity_s5 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q2d5+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q7d5+
    (-3*g*x)*Integer.read (place x t c r g) q11d4+
    (30*g*x)*Integer.read (place x t c r g) q12d4+
    (54*r)*Integer.read (place x t c r g) q13d5+
    (12+6*c)*Integer.read (place x t c r g) q14d5+
    (576-72*c-36*g-72*r-36*g*t)*Integer.read (place x t c r g) q15d5+
    (-9-36*c-54*t-27*t^2)*Integer.read (place x t c r g) q16d5+
    (-354+120*c+28*g+36*r+612*t-8*c*g-36*g*t-24*r*t-54*t^2)*Integer.read (place x t c r g) q17d5=0 := by
  have v := exact_zero (place x t c r g) valid_s5 check_s5
  simp only [ws5,pairing,read_ps2d0,read_ps7d0,read_ps11d1,read_ps12d1,read_ps13d0,read_ps14d0,read_ps15d0,read_ps16d0,read_ps17d0,add_zero] at v
  linear_combination v

def ws6 : List (IP × IP) := [(ps2d0,q2d6),(ps7d0,q7d6),(ps13d0,q13d6),(ps14d0,q14d6),(ps15d0,q15d6),(ps16d0,q16d6),(ps17d0,q17d6)]

theorem valid_s6 : admissible ws6=true := by
  simp only [ws6,admissible,ok_ps2d0,ok_q2d6,ok_ps7d0,ok_q7d6,ok_ps13d0,ok_q13d6,ok_ps14d0,ok_q14d6,ok_ps15d0,ok_q15d6,ok_ps16d0,ok_q16d6,ok_ps17d0,ok_q17d6,Bool.true_and]

theorem check_s6 : collect 8 (blocks ws6)=[] := by decide +kernel

theorem identity_s6 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q2d6+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q7d6+
    (54*r)*Integer.read (place x t c r g) q13d6+
    (12+6*c)*Integer.read (place x t c r g) q14d6+
    (576-72*c-36*g-72*r-36*g*t)*Integer.read (place x t c r g) q15d6+
    (-9-36*c-54*t-27*t^2)*Integer.read (place x t c r g) q16d6+
    (-354+120*c+28*g+36*r+612*t-8*c*g-36*g*t-24*r*t-54*t^2)*Integer.read (place x t c r g) q17d6=0 := by
  have v := exact_zero (place x t c r g) valid_s6 check_s6
  simp only [ws6,pairing,read_ps2d0,read_ps7d0,read_ps13d0,read_ps14d0,read_ps15d0,read_ps16d0,read_ps17d0,add_zero] at v
  linear_combination v

def ws7 : List (IP × IP) := [(ps2d0,q2d7),(ps7d0,q7d7),(ps13d0,q13d7),(ps14d0,q14d7),(ps15d0,q15d7),(ps16d0,q16d7),(ps17d0,q17d7)]

theorem valid_s7 : admissible ws7=true := by
  simp only [ws7,admissible,ok_ps2d0,ok_q2d7,ok_ps7d0,ok_q7d7,ok_ps13d0,ok_q13d7,ok_ps14d0,ok_q14d7,ok_ps15d0,ok_q15d7,ok_ps16d0,ok_q16d7,ok_ps17d0,ok_q17d7,Bool.true_and]

theorem check_s7 : collect 8 (blocks ws7)=[] := by decide +kernel

theorem identity_s7 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q2d7+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q7d7+
    (54*r)*Integer.read (place x t c r g) q13d7+
    (12+6*c)*Integer.read (place x t c r g) q14d7+
    (576-72*c-36*g-72*r-36*g*t)*Integer.read (place x t c r g) q15d7+
    (-9-36*c-54*t-27*t^2)*Integer.read (place x t c r g) q16d7+
    (-354+120*c+28*g+36*r+612*t-8*c*g-36*g*t-24*r*t-54*t^2)*Integer.read (place x t c r g) q17d7=0 := by
  have v := exact_zero (place x t c r g) valid_s7 check_s7
  simp only [ws7,pairing,read_ps2d0,read_ps7d0,read_ps13d0,read_ps14d0,read_ps15d0,read_ps16d0,read_ps17d0,add_zero] at v
  linear_combination v

#print axioms check_s5
#print axioms identity_s5
#print axioms check_s6
#print axioms identity_s6
#print axioms check_s7
#print axioms identity_s7
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
