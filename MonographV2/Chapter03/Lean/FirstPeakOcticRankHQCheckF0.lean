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

def wf0 : List (IP × IP) := [(pf1d0,q1d0),(pf6d0,q6d0),(pf10d0,q10d0),(pf11d0,q11d0),(pf12d0,q12d0),(pf13d0,q13d0),(pf14d0,q14d0),(pf15d0,q15d0),(pf16d0,q16d0),(pf17d0,q17d0)]

theorem valid_f0 : admissible wf0=true := by
  simp only [wf0,admissible,ok_pf1d0,ok_q1d0,ok_pf6d0,ok_q6d0,ok_pf10d0,ok_q10d0,ok_pf11d0,ok_q11d0,ok_pf12d0,ok_q12d0,ok_pf13d0,ok_q13d0,ok_pf14d0,ok_q14d0,ok_pf15d0,ok_q15d0,ok_pf16d0,ok_q16d0,ok_pf17d0,ok_q17d0,Bool.true_and]

theorem check_f0 : collect 8 (blocks wf0)=[] := by decide +kernel

theorem identity_f0 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q1d0+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q6d0+
    (4*g)*Integer.read (place x t c r g) q10d0+
    (120)*Integer.read (place x t c r g) q11d0+
    (720-240*g+12*g^2)*Integer.read (place x t c r g) q12d0+
    (40-2*g-2*g*t)*Integer.read (place x t c r g) q13d0+
    (7-6*t-3*t^2)*Integer.read (place x t c r g) q14d0+
    (252-16*g-36*r+504*t-12*c*g-72*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q15d0+
    (-2-6*c-8*t-6*c*t-18*t^2)*Integer.read (place x t c r g) q16d0+
    (-252+204*c+20*g+28*r+672*t-12*c*g-8*c*r-36*c*t-36*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q17d0=0 := by
  have v := exact_zero (place x t c r g) valid_f0 check_f0
  simp only [wf0,pairing,read_pf1d0,read_pf6d0,read_pf10d0,read_pf11d0,read_pf12d0,read_pf13d0,read_pf14d0,read_pf15d0,read_pf16d0,read_pf17d0,add_zero] at v
  linear_combination v

def wf1 : List (IP × IP) := [(pf1d0,q1d1),(pf6d0,q6d1),(pf10d0,q10d1),(pf11d0,q11d1),(pf11d1,q11d0),(pf12d0,q12d1),(pf12d1,q12d0),(pf13d0,q13d1),(pf14d0,q14d1),(pf15d0,q15d1),(pf16d0,q16d1),(pf17d0,q17d1)]

theorem valid_f1 : admissible wf1=true := by
  simp only [wf1,admissible,ok_pf1d0,ok_q1d1,ok_pf6d0,ok_q6d1,ok_pf10d0,ok_q10d1,ok_pf11d0,ok_q11d1,ok_pf11d1,ok_q11d0,ok_pf12d0,ok_q12d1,ok_pf12d1,ok_q12d0,ok_pf13d0,ok_q13d1,ok_pf14d0,ok_q14d1,ok_pf15d0,ok_q15d1,ok_pf16d0,ok_q16d1,ok_pf17d0,ok_q17d1,Bool.true_and]

theorem check_f1 : collect 8 (blocks wf1)=[] := by decide +kernel

theorem identity_f1 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q1d1+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q6d1+
    (4*g)*Integer.read (place x t c r g) q10d1+
    (120)*Integer.read (place x t c r g) q11d1+
    (180*x+3*r*x)*Integer.read (place x t c r g) q11d0+
    (720-240*g+12*g^2)*Integer.read (place x t c r g) q12d1+
    (1080*x-240*g*x+18*r*x+8*g^2*x)*Integer.read (place x t c r g) q12d0+
    (40-2*g-2*g*t)*Integer.read (place x t c r g) q13d1+
    (7-6*t-3*t^2)*Integer.read (place x t c r g) q14d1+
    (252-16*g-36*r+504*t-12*c*g-72*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q15d1+
    (-2-6*c-8*t-6*c*t-18*t^2)*Integer.read (place x t c r g) q16d1+
    (-252+204*c+20*g+28*r+672*t-12*c*g-8*c*r-36*c*t-36*g*t-36*r*t-108*t^2)*Integer.read (place x t c r g) q17d1=0 := by
  have v := exact_zero (place x t c r g) valid_f1 check_f1
  simp only [wf1,pairing,read_pf1d0,read_pf6d0,read_pf10d0,read_pf11d0,read_pf11d1,read_pf12d0,read_pf12d1,read_pf13d0,read_pf14d0,read_pf15d0,read_pf16d0,read_pf17d0,add_zero] at v
  linear_combination v

#print axioms check_f0
#print axioms identity_f0
#print axioms check_f1
#print axioms identity_f1
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HQ
