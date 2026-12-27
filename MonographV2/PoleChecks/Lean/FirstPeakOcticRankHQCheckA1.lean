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

def wa2 : List (IP × IP) := [(pa0d0,q0d2),(pa5d0,q5d2),(pa10d0,q10d2),(pa12d0,q12d2),(pa12d1,q12d1),(pa12d2,q12d0),(pa13d0,q13d2),(pa15d0,q15d2),(pa17d0,q17d2)]

theorem valid_a2 : admissible wa2=true := by
  simp only [wa2,admissible,ok_pa0d0,ok_q0d2,ok_pa5d0,ok_q5d2,ok_pa10d0,ok_q10d2,ok_pa12d0,ok_q12d2,ok_pa12d1,ok_q12d1,ok_pa12d2,ok_q12d0,ok_pa13d0,ok_q13d2,ok_pa15d0,ok_q15d2,ok_pa17d0,ok_q17d2,Bool.true_and]

theorem check_a2 : collect 8 (blocks wa2)=[] := by decide +kernel

theorem identity_a2 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q0d2+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q5d2+
    (4*g^2)*Integer.read (place x t c r g) q10d2+
    (3840*g-480*g^2+12*g^3)*Integer.read (place x t c r g) q12d2+
    (5760*g*x-480*g^2*x+96*g*r*x+8*g^3*x)*Integer.read (place x t c r g) q12d1+
    (3840*g*x^2-160*g^2*x^2)*Integer.read (place x t c r g) q12d0+
    (-480+80*g-2*g^2+6*r^2-2*g^2*t)*Integer.read (place x t c r g) q13d2+
    (-4608+504*g+1152*r-2880*t-144*c*r-16*g^2-72*g*r+1008*g*t-72*r^2-12*c*g^2-72*g^2*t-72*g*r*t-216*g*t^2)*Integer.read (place x t c r g) q15d2+
    (2880-3840*c-480*g-672*r-11520*t+480*c*g+384*c*r+20*g^2+56*g*r+1440*g*t+36*r^2+1440*r*t-12*c*g^2-16*c*g*r-36*g^2*t-72*g*r*t-24*r^2*t)*Integer.read (place x t c r g) q17d2=0 := by
  have v := exact_zero (place x t c r g) valid_a2 check_a2
  simp only [wa2,pairing,read_pa0d0,read_pa5d0,read_pa10d0,read_pa12d0,read_pa12d1,read_pa12d2,read_pa13d0,read_pa15d0,read_pa17d0,add_zero] at v
  linear_combination v

def wa3 : List (IP × IP) := [(pa0d0,q0d3),(pa5d0,q5d3),(pa10d0,q10d3),(pa12d0,q12d3),(pa12d1,q12d2),(pa12d2,q12d1),(pa12d3,q12d0),(pa13d0,q13d3),(pa15d0,q15d3),(pa17d0,q17d3)]

theorem valid_a3 : admissible wa3=true := by
  simp only [wa3,admissible,ok_pa0d0,ok_q0d3,ok_pa5d0,ok_q5d3,ok_pa10d0,ok_q10d3,ok_pa12d0,ok_q12d3,ok_pa12d1,ok_q12d2,ok_pa12d2,ok_q12d1,ok_pa12d3,ok_q12d0,ok_pa13d0,ok_q13d3,ok_pa15d0,ok_q15d3,ok_pa17d0,ok_q17d3,Bool.true_and]

theorem check_a3 : collect 8 (blocks wa3)=[] := by decide +kernel

theorem identity_a3 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q0d3+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q5d3+
    (4*g^2)*Integer.read (place x t c r g) q10d3+
    (3840*g-480*g^2+12*g^3)*Integer.read (place x t c r g) q12d3+
    (5760*g*x-480*g^2*x+96*g*r*x+8*g^3*x)*Integer.read (place x t c r g) q12d2+
    (3840*g*x^2-160*g^2*x^2)*Integer.read (place x t c r g) q12d1+
    (768*g*x^3)*Integer.read (place x t c r g) q12d0+
    (-480+80*g-2*g^2+6*r^2-2*g^2*t)*Integer.read (place x t c r g) q13d3+
    (-4608+504*g+1152*r-2880*t-144*c*r-16*g^2-72*g*r+1008*g*t-72*r^2-12*c*g^2-72*g^2*t-72*g*r*t-216*g*t^2)*Integer.read (place x t c r g) q15d3+
    (2880-3840*c-480*g-672*r-11520*t+480*c*g+384*c*r+20*g^2+56*g*r+1440*g*t+36*r^2+1440*r*t-12*c*g^2-16*c*g*r-36*g^2*t-72*g*r*t-24*r^2*t)*Integer.read (place x t c r g) q17d3=0 := by
  have v := exact_zero (place x t c r g) valid_a3 check_a3
  simp only [wa3,pairing,read_pa0d0,read_pa5d0,read_pa10d0,read_pa12d0,read_pa12d1,read_pa12d2,read_pa12d3,read_pa13d0,read_pa15d0,read_pa17d0,add_zero] at v
  linear_combination v

def wa4 : List (IP × IP) := [(pa0d0,q0d4),(pa5d0,q5d4),(pa10d0,q10d4),(pa12d0,q12d4),(pa12d1,q12d3),(pa12d2,q12d2),(pa12d3,q12d1),(pa13d0,q13d4),(pa15d0,q15d4),(pa17d0,q17d4)]

theorem valid_a4 : admissible wa4=true := by
  simp only [wa4,admissible,ok_pa0d0,ok_q0d4,ok_pa5d0,ok_q5d4,ok_pa10d0,ok_q10d4,ok_pa12d0,ok_q12d4,ok_pa12d1,ok_q12d3,ok_pa12d2,ok_q12d2,ok_pa12d3,ok_q12d1,ok_pa13d0,ok_q13d4,ok_pa15d0,ok_q15d4,ok_pa17d0,ok_q17d4,Bool.true_and]

theorem check_a4 : collect 8 (blocks wa4)=[] := by decide +kernel

theorem identity_a4 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q0d4+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q5d4+
    (4*g^2)*Integer.read (place x t c r g) q10d4+
    (3840*g-480*g^2+12*g^3)*Integer.read (place x t c r g) q12d4+
    (5760*g*x-480*g^2*x+96*g*r*x+8*g^3*x)*Integer.read (place x t c r g) q12d3+
    (3840*g*x^2-160*g^2*x^2)*Integer.read (place x t c r g) q12d2+
    (768*g*x^3)*Integer.read (place x t c r g) q12d1+
    (-480+80*g-2*g^2+6*r^2-2*g^2*t)*Integer.read (place x t c r g) q13d4+
    (-4608+504*g+1152*r-2880*t-144*c*r-16*g^2-72*g*r+1008*g*t-72*r^2-12*c*g^2-72*g^2*t-72*g*r*t-216*g*t^2)*Integer.read (place x t c r g) q15d4+
    (2880-3840*c-480*g-672*r-11520*t+480*c*g+384*c*r+20*g^2+56*g*r+1440*g*t+36*r^2+1440*r*t-12*c*g^2-16*c*g*r-36*g^2*t-72*g*r*t-24*r^2*t)*Integer.read (place x t c r g) q17d4=0 := by
  have v := exact_zero (place x t c r g) valid_a4 check_a4
  simp only [wa4,pairing,read_pa0d0,read_pa5d0,read_pa10d0,read_pa12d0,read_pa12d1,read_pa12d2,read_pa12d3,read_pa13d0,read_pa15d0,read_pa17d0,add_zero] at v
  linear_combination v

#print axioms check_a2
#print axioms identity_a2
#print axioms check_a3
#print axioms identity_a3
#print axioms check_a4
#print axioms identity_a4
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HQ
