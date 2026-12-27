import FirstPeakOcticRankHQRows
import FirstPeakOcticRankHQTable0
import FirstPeakOcticRankHQTable1
import FirstPeakOcticRankHQTable2
import FirstPeakOcticRankHQTable3
import FirstPeakOcticRankHQTable4
import FirstPeakOcticRankHQTable5

/-! Exact integer convolution in the a direction. The identity is split only by the power of the half-difference. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HQ
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 72000000
set_option maxRecDepth 92000

variable {K : Type} [Field K]

def wa0 : List (IP × IP) := [(pa0d0,q0d0),(pa5d0,q5d0),(pa10d0,q10d0),(pa12d0,q12d0),(pa13d0,q13d0),(pa15d0,q15d0),(pa17d0,q17d0)]

theorem valid_a0 : admissible wa0=true := by
  simp only [wa0,admissible,ok_pa0d0,ok_q0d0,ok_pa5d0,ok_q5d0,ok_pa10d0,ok_q10d0,ok_pa12d0,ok_q12d0,ok_pa13d0,ok_q13d0,ok_pa15d0,ok_q15d0,ok_pa17d0,ok_q17d0,Bool.true_and]

theorem check_a0 : collect 8 (blocks wa0)=[] := by decide +kernel

theorem identity_a0 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q0d0+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q5d0+
    (4*g^2)*Integer.read (place x t c r g) q10d0+
    (3840*g-480*g^2+12*g^3)*Integer.read (place x t c r g) q12d0+
    (-480+80*g-2*g^2+6*r^2-2*g^2*t)*Integer.read (place x t c r g) q13d0+
    (-4608+504*g+1152*r-2880*t-144*c*r-16*g^2-72*g*r+1008*g*t-72*r^2-12*c*g^2-72*g^2*t-72*g*r*t-216*g*t^2)*Integer.read (place x t c r g) q15d0+
    (2880-3840*c-480*g-672*r-11520*t+480*c*g+384*c*r+20*g^2+56*g*r+1440*g*t+36*r^2+1440*r*t-12*c*g^2-16*c*g*r-36*g^2*t-72*g*r*t-24*r^2*t)*Integer.read (place x t c r g) q17d0=0 := by
  have v := exact_zero (place x t c r g) valid_a0 check_a0
  simp only [wa0,pairing,read_pa0d0,read_pa5d0,read_pa10d0,read_pa12d0,read_pa13d0,read_pa15d0,read_pa17d0,add_zero] at v
  linear_combination v

def wa1 : List (IP × IP) := [(pa0d0,q0d1),(pa5d0,q5d1),(pa10d0,q10d1),(pa12d0,q12d1),(pa12d1,q12d0),(pa13d0,q13d1),(pa15d0,q15d1),(pa17d0,q17d1)]

theorem valid_a1 : admissible wa1=true := by
  simp only [wa1,admissible,ok_pa0d0,ok_q0d1,ok_pa5d0,ok_q5d1,ok_pa10d0,ok_q10d1,ok_pa12d0,ok_q12d1,ok_pa12d1,ok_q12d0,ok_pa13d0,ok_q13d1,ok_pa15d0,ok_q15d1,ok_pa17d0,ok_q17d1,Bool.true_and]

theorem check_a1 : collect 8 (blocks wa1)=[] := by decide +kernel

theorem identity_a1 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q0d1+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q5d1+
    (4*g^2)*Integer.read (place x t c r g) q10d1+
    (3840*g-480*g^2+12*g^3)*Integer.read (place x t c r g) q12d1+
    (5760*g*x-480*g^2*x+96*g*r*x+8*g^3*x)*Integer.read (place x t c r g) q12d0+
    (-480+80*g-2*g^2+6*r^2-2*g^2*t)*Integer.read (place x t c r g) q13d1+
    (-4608+504*g+1152*r-2880*t-144*c*r-16*g^2-72*g*r+1008*g*t-72*r^2-12*c*g^2-72*g^2*t-72*g*r*t-216*g*t^2)*Integer.read (place x t c r g) q15d1+
    (2880-3840*c-480*g-672*r-11520*t+480*c*g+384*c*r+20*g^2+56*g*r+1440*g*t+36*r^2+1440*r*t-12*c*g^2-16*c*g*r-36*g^2*t-72*g*r*t-24*r^2*t)*Integer.read (place x t c r g) q17d1=0 := by
  have v := exact_zero (place x t c r g) valid_a1 check_a1
  simp only [wa1,pairing,read_pa0d0,read_pa5d0,read_pa10d0,read_pa12d0,read_pa12d1,read_pa13d0,read_pa15d0,read_pa17d0,add_zero] at v
  linear_combination v

#print axioms check_a0
#print axioms identity_a0
#print axioms check_a1
#print axioms identity_a1
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HQ
