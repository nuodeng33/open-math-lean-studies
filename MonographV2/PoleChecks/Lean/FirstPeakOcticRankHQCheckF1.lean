import FirstPeakOcticRankHQRows
import FirstPeakOcticRankHQTable0
import FirstPeakOcticRankHQTable1
import FirstPeakOcticRankHQTable2
import FirstPeakOcticRankHQTable3
import FirstPeakOcticRankHQTable4
import FirstPeakOcticRankHQTable5

/-! Exact integer convolution in the f direction. The identity is split only by the power of the half-difference. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HQ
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
    (40-2*g-2*g*t)*Integer.read (place x t c r g) q13d2+
    (7-6*t-3*t^2)*Integer.read (place x t c r g) q14d2+
    (252-16*g-36*r+504*t-12*c*g-72*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q15d2+
    (-2-6*c-8*t-6*c*t-18*t^2)*Integer.read (place x t c r g) q16d2+
    (-252+204*c+20*g+28*r+672*t-12*c*g-8*c*r-36*c*t-36*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q17d2=0 := by
  have v := exact_zero (place x t c r g) valid_f2 check_f2
  simp only [wf2,pairing,read_pf1d0,read_pf6d0,read_pf10d0,read_pf11d0,read_pf11d1,read_pf11d2,read_pf12d0,read_pf12d1,read_pf12d2,read_pf13d0,read_pf14d0,read_pf15d0,read_pf16d0,read_pf17d0,add_zero] at v
  linear_combination v

def wf3 : List (IP × IP) := [(pf1d0,q1d3),(pf10d0,q10d3),(pf11d0,q11d3),(pf11d1,q11d2),(pf11d2,q11d1),(pf11d3,q11d0),(pf12d0,q12d3),(pf12d1,q12d2),(pf12d2,q12d1),(pf12d3,q12d0),(pf13d0,q13d3),(pf14d0,q14d3),(pf15d0,q15d3),(pf16d0,q16d3),(pf17d0,q17d3)]

theorem valid_f3 : admissible wf3=true := by
  simp only [wf3,admissible,ok_pf1d0,ok_q1d3,ok_pf10d0,ok_q10d3,ok_pf11d0,ok_q11d3,ok_pf11d1,ok_q11d2,ok_pf11d2,ok_q11d1,ok_pf11d3,ok_q11d0,ok_pf12d0,ok_q12d3,ok_pf12d1,ok_q12d2,ok_pf12d2,ok_q12d1,ok_pf12d3,ok_q12d0,ok_pf13d0,ok_q13d3,ok_pf14d0,ok_q14d3,ok_pf15d0,ok_q15d3,ok_pf16d0,ok_q16d3,ok_pf17d0,ok_q17d3,Bool.true_and]

theorem check_f3 : collect 8 (blocks wf3)=[] := by decide +kernel

theorem identity_f3 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q1d3+
    (4*g)*Integer.read (place x t c r g) q10d3+
    (120)*Integer.read (place x t c r g) q11d3+
    (180*x+3*r*x)*Integer.read (place x t c r g) q11d2+
    (120*x^2)*Integer.read (place x t c r g) q11d1+
    (24*x^3)*Integer.read (place x t c r g) q11d0+
    (720-240*g+12*g^2)*Integer.read (place x t c r g) q12d3+
    (1080*x-240*g*x+18*r*x+8*g^2*x)*Integer.read (place x t c r g) q12d2+
    (720*x^2-80*g*x^2)*Integer.read (place x t c r g) q12d1+
    (144*x^3)*Integer.read (place x t c r g) q12d0+
    (40-2*g-2*g*t)*Integer.read (place x t c r g) q13d3+
    (7-6*t-3*t^2)*Integer.read (place x t c r g) q14d3+
    (252-16*g-36*r+504*t-12*c*g-72*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q15d3+
    (-2-6*c-8*t-6*c*t-18*t^2)*Integer.read (place x t c r g) q16d3+
    (-252+204*c+20*g+28*r+672*t-12*c*g-8*c*r-36*c*t-36*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q17d3=0 := by
  have v := exact_zero (place x t c r g) valid_f3 check_f3
  simp only [wf3,pairing,read_pf1d0,read_pf10d0,read_pf11d0,read_pf11d1,read_pf11d2,read_pf11d3,read_pf12d0,read_pf12d1,read_pf12d2,read_pf12d3,read_pf13d0,read_pf14d0,read_pf15d0,read_pf16d0,read_pf17d0,add_zero] at v
  linear_combination v

def wf4 : List (IP × IP) := [(pf1d0,q1d4),(pf10d0,q10d4),(pf11d0,q11d4),(pf11d1,q11d3),(pf11d2,q11d2),(pf11d3,q11d1),(pf12d0,q12d4),(pf12d1,q12d3),(pf12d2,q12d2),(pf12d3,q12d1),(pf13d0,q13d4),(pf14d0,q14d4),(pf15d0,q15d4),(pf16d0,q16d4),(pf17d0,q17d4)]

theorem valid_f4 : admissible wf4=true := by
  simp only [wf4,admissible,ok_pf1d0,ok_q1d4,ok_pf10d0,ok_q10d4,ok_pf11d0,ok_q11d4,ok_pf11d1,ok_q11d3,ok_pf11d2,ok_q11d2,ok_pf11d3,ok_q11d1,ok_pf12d0,ok_q12d4,ok_pf12d1,ok_q12d3,ok_pf12d2,ok_q12d2,ok_pf12d3,ok_q12d1,ok_pf13d0,ok_q13d4,ok_pf14d0,ok_q14d4,ok_pf15d0,ok_q15d4,ok_pf16d0,ok_q16d4,ok_pf17d0,ok_q17d4,Bool.true_and]

theorem check_f4 : collect 8 (blocks wf4)=[] := by decide +kernel

theorem identity_f4 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q1d4+
    (4*g)*Integer.read (place x t c r g) q10d4+
    (120)*Integer.read (place x t c r g) q11d4+
    (180*x+3*r*x)*Integer.read (place x t c r g) q11d3+
    (120*x^2)*Integer.read (place x t c r g) q11d2+
    (24*x^3)*Integer.read (place x t c r g) q11d1+
    (720-240*g+12*g^2)*Integer.read (place x t c r g) q12d4+
    (1080*x-240*g*x+18*r*x+8*g^2*x)*Integer.read (place x t c r g) q12d3+
    (720*x^2-80*g*x^2)*Integer.read (place x t c r g) q12d2+
    (144*x^3)*Integer.read (place x t c r g) q12d1+
    (40-2*g-2*g*t)*Integer.read (place x t c r g) q13d4+
    (7-6*t-3*t^2)*Integer.read (place x t c r g) q14d4+
    (252-16*g-36*r+504*t-12*c*g-72*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q15d4+
    (-2-6*c-8*t-6*c*t-18*t^2)*Integer.read (place x t c r g) q16d4+
    (-252+204*c+20*g+28*r+672*t-12*c*g-8*c*r-36*c*t-36*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q17d4=0 := by
  have v := exact_zero (place x t c r g) valid_f4 check_f4
  simp only [wf4,pairing,read_pf1d0,read_pf10d0,read_pf11d0,read_pf11d1,read_pf11d2,read_pf11d3,read_pf12d0,read_pf12d1,read_pf12d2,read_pf12d3,read_pf13d0,read_pf14d0,read_pf15d0,read_pf16d0,read_pf17d0,add_zero] at v
  linear_combination v

def wf5 : List (IP × IP) := [(pf1d0,q1d5),(pf10d0,q10d5),(pf11d1,q11d4),(pf11d2,q11d3),(pf11d3,q11d2),(pf12d1,q12d4),(pf12d2,q12d3),(pf12d3,q12d2),(pf13d0,q13d5),(pf14d0,q14d5),(pf15d0,q15d5),(pf16d0,q16d5),(pf17d0,q17d5)]

theorem valid_f5 : admissible wf5=true := by
  simp only [wf5,admissible,ok_pf1d0,ok_q1d5,ok_pf10d0,ok_q10d5,ok_pf11d1,ok_q11d4,ok_pf11d2,ok_q11d3,ok_pf11d3,ok_q11d2,ok_pf12d1,ok_q12d4,ok_pf12d2,ok_q12d3,ok_pf12d3,ok_q12d2,ok_pf13d0,ok_q13d5,ok_pf14d0,ok_q14d5,ok_pf15d0,ok_q15d5,ok_pf16d0,ok_q16d5,ok_pf17d0,ok_q17d5,Bool.true_and]

theorem check_f5 : collect 8 (blocks wf5)=[] := by decide +kernel

theorem identity_f5 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q1d5+
    (4*g)*Integer.read (place x t c r g) q10d5+
    (180*x+3*r*x)*Integer.read (place x t c r g) q11d4+
    (120*x^2)*Integer.read (place x t c r g) q11d3+
    (24*x^3)*Integer.read (place x t c r g) q11d2+
    (1080*x-240*g*x+18*r*x+8*g^2*x)*Integer.read (place x t c r g) q12d4+
    (720*x^2-80*g*x^2)*Integer.read (place x t c r g) q12d3+
    (144*x^3)*Integer.read (place x t c r g) q12d2+
    (40-2*g-2*g*t)*Integer.read (place x t c r g) q13d5+
    (7-6*t-3*t^2)*Integer.read (place x t c r g) q14d5+
    (252-16*g-36*r+504*t-12*c*g-72*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q15d5+
    (-2-6*c-8*t-6*c*t-18*t^2)*Integer.read (place x t c r g) q16d5+
    (-252+204*c+20*g+28*r+672*t-12*c*g-8*c*r-36*c*t-36*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q17d5=0 := by
  have v := exact_zero (place x t c r g) valid_f5 check_f5
  simp only [wf5,pairing,read_pf1d0,read_pf10d0,read_pf11d1,read_pf11d2,read_pf11d3,read_pf12d1,read_pf12d2,read_pf12d3,read_pf13d0,read_pf14d0,read_pf15d0,read_pf16d0,read_pf17d0,add_zero] at v
  linear_combination v

#print axioms check_f2
#print axioms identity_f2
#print axioms check_f3
#print axioms identity_f3
#print axioms check_f4
#print axioms identity_f4
#print axioms check_f5
#print axioms identity_f5
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HQ
