import FirstPeakOcticRankHPRows
import FirstPeakOcticRankHPTable1
import FirstPeakOcticRankHPTable9
import FirstPeakOcticRankHPTable16
import FirstPeakOcticRankHPTable18
import FirstPeakOcticRankHPTable20
import FirstPeakOcticRankHPTable22
import FirstPeakOcticRankHPTable25
import FirstPeakOcticRankHPTable23
import FirstPeakOcticRankHPTable2

/-! Exact integer convolution in the a direction. The identity is split only by the power of the half-difference. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 72000000
set_option maxRecDepth 92000

variable {K : Type} [Field K]

def wa5 : List (IP × IP) := [(pa0d0,q0d5),(pa5d0,q5d5),(pa10d0,q10d5),(pa12d1,q12d4),(pa12d2,q12d3),(pa12d3,q12d2),(pa13d0,q13d5),(pa15d0,q15d5),(pa17d0,q17d5)]

theorem valid_a5 : admissible wa5=true := by
  simp only [wa5,admissible,ok_pa0d0,ok_q0d5,ok_pa5d0,ok_q5d5,ok_pa10d0,ok_q10d5,ok_pa12d1,ok_q12d4,ok_pa12d2,ok_q12d3,ok_pa12d3,ok_q12d2,ok_pa13d0,ok_q13d5,ok_pa15d0,ok_q15d5,ok_pa17d0,ok_q17d5,Bool.true_and]

theorem check_a5 : collect 8 (blocks wa5)=[] := by decide +kernel

theorem identity_a5 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q0d5+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q5d5+
    (4*g^2)*Integer.read (place x t c r g) q10d5+
    (5760*g*x-480*g^2*x+96*g*r*x+8*g^3*x)*Integer.read (place x t c r g) q12d4+
    (3840*g*x^2-160*g^2*x^2)*Integer.read (place x t c r g) q12d3+
    (768*g*x^3)*Integer.read (place x t c r g) q12d2+
    (-4320+720*g-18*g^2+54*r^2-18*g^2*t)*Integer.read (place x t c r g) q13d5+
    (-4608+504*g+1152*r-2880*t-144*c*r-16*g^2-72*g*r+1008*g*t-72*r^2-12*c*g^2-72*g^2*t-72*g*r*t-216*g*t^2)*Integer.read (place x t c r g) q15d5+
    (2880-3840*c-480*g-672*r-11520*t+480*c*g+384*c*r+20*g^2+56*g*r+1440*g*t+36*r^2+1440*r*t-12*c*g^2-16*c*g*r-36*g^2*t-72*g*r*t-24*r^2*t)*Integer.read (place x t c r g) q17d5=0 := by
  have v := exact_zero (place x t c r g) valid_a5 check_a5
  simp only [wa5,pairing,read_pa0d0,read_pa5d0,read_pa10d0,read_pa12d1,read_pa12d2,read_pa12d3,read_pa13d0,read_pa15d0,read_pa17d0,add_zero] at v
  linear_combination v

def wa6 : List (IP × IP) := [(pa0d0,q0d6),(pa5d0,q5d6),(pa10d0,q10d6),(pa12d2,q12d4),(pa12d3,q12d3),(pa13d0,q13d6),(pa15d0,q15d6),(pa17d0,q17d6)]

theorem valid_a6 : admissible wa6=true := by
  simp only [wa6,admissible,ok_pa0d0,ok_q0d6,ok_pa5d0,ok_q5d6,ok_pa10d0,ok_q10d6,ok_pa12d2,ok_q12d4,ok_pa12d3,ok_q12d3,ok_pa13d0,ok_q13d6,ok_pa15d0,ok_q15d6,ok_pa17d0,ok_q17d6,Bool.true_and]

theorem check_a6 : collect 8 (blocks wa6)=[] := by decide +kernel

theorem identity_a6 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q0d6+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q5d6+
    (4*g^2)*Integer.read (place x t c r g) q10d6+
    (3840*g*x^2-160*g^2*x^2)*Integer.read (place x t c r g) q12d4+
    (768*g*x^3)*Integer.read (place x t c r g) q12d3+
    (-4320+720*g-18*g^2+54*r^2-18*g^2*t)*Integer.read (place x t c r g) q13d6+
    (-4608+504*g+1152*r-2880*t-144*c*r-16*g^2-72*g*r+1008*g*t-72*r^2-12*c*g^2-72*g^2*t-72*g*r*t-216*g*t^2)*Integer.read (place x t c r g) q15d6+
    (2880-3840*c-480*g-672*r-11520*t+480*c*g+384*c*r+20*g^2+56*g*r+1440*g*t+36*r^2+1440*r*t-12*c*g^2-16*c*g*r-36*g^2*t-72*g*r*t-24*r^2*t)*Integer.read (place x t c r g) q17d6=0 := by
  have v := exact_zero (place x t c r g) valid_a6 check_a6
  simp only [wa6,pairing,read_pa0d0,read_pa5d0,read_pa10d0,read_pa12d2,read_pa12d3,read_pa13d0,read_pa15d0,read_pa17d0,add_zero] at v
  linear_combination v

def wa7 : List (IP × IP) := [(pa0d0,q0d7),(pa5d0,q5d7),(pa12d3,q12d4),(pa13d0,q13d7),(pa15d0,q15d7),(pa17d0,q17d7)]

theorem valid_a7 : admissible wa7=true := by
  simp only [wa7,admissible,ok_pa0d0,ok_q0d7,ok_pa5d0,ok_q5d7,ok_pa12d3,ok_q12d4,ok_pa13d0,ok_q13d7,ok_pa15d0,ok_q15d7,ok_pa17d0,ok_q17d7,Bool.true_and]

theorem check_a7 : collect 8 (blocks wa7)=[] := by decide +kernel

theorem identity_a7 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q0d7+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q5d7+
    (768*g*x^3)*Integer.read (place x t c r g) q12d4+
    (-4320+720*g-18*g^2+54*r^2-18*g^2*t)*Integer.read (place x t c r g) q13d7+
    (-4608+504*g+1152*r-2880*t-144*c*r-16*g^2-72*g*r+1008*g*t-72*r^2-12*c*g^2-72*g^2*t-72*g*r*t-216*g*t^2)*Integer.read (place x t c r g) q15d7+
    (2880-3840*c-480*g-672*r-11520*t+480*c*g+384*c*r+20*g^2+56*g*r+1440*g*t+36*r^2+1440*r*t-12*c*g^2-16*c*g*r-36*g^2*t-72*g*r*t-24*r^2*t)*Integer.read (place x t c r g) q17d7=0 := by
  have v := exact_zero (place x t c r g) valid_a7 check_a7
  simp only [wa7,pairing,read_pa0d0,read_pa5d0,read_pa12d3,read_pa13d0,read_pa15d0,read_pa17d0,add_zero] at v
  linear_combination v

#print axioms check_a5
#print axioms identity_a5
#print axioms check_a6
#print axioms identity_a6
#print axioms check_a7
#print axioms identity_a7
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
