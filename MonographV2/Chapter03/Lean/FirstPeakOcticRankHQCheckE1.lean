import FirstPeakOcticRankHQRows
import FirstPeakOcticRankHQTable1
import FirstPeakOcticRankHQTable2
import FirstPeakOcticRankHQTable3
import FirstPeakOcticRankHQTable4
import FirstPeakOcticRankHQTable5

/-! Exact integer convolution in the e direction. The identity is split only by the power of the half-difference. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HQ
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 72000000
set_option maxRecDepth 92000

variable {K : Type} [Field K]

def we2 : List (IP × IP) := [(pe4d0,q4d2),(pe9d0,q9d2),(pe10d0,q10d2),(pe10d1,q10d1),(pe11d0,q11d2),(pe11d1,q11d1),(pe11d2,q11d0),(pe12d0,q12d2),(pe12d1,q12d1),(pe12d2,q12d0),(pe13d0,q13d2),(pe14d0,q14d2),(pe15d0,q15d2),(pe16d0,q16d2),(pe17d0,q17d2)]

theorem valid_e2 : admissible we2=true := by
  simp only [we2,admissible,ok_pe4d0,ok_q4d2,ok_pe9d0,ok_q9d2,ok_pe10d0,ok_q10d2,ok_pe10d1,ok_q10d1,ok_pe11d0,ok_q11d2,ok_pe11d1,ok_q11d1,ok_pe11d2,ok_q11d0,ok_pe12d0,ok_q12d2,ok_pe12d1,ok_q12d1,ok_pe12d2,ok_q12d0,ok_pe13d0,ok_q13d2,ok_pe14d0,ok_q14d2,ok_pe15d0,ok_q15d2,ok_pe16d0,ok_q16d2,ok_pe17d0,ok_q17d2,Bool.true_and]

theorem check_e2 : collect 8 (blocks we2)=[] := by decide +kernel

theorem identity_e2 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q4d2+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q9d2+
    (-12)*Integer.read (place x t c r g) q10d2+
    (-6*x)*Integer.read (place x t c r g) q10d1+
    (-3*g)*Integer.read (place x t c r g) q11d2+
    (-3*g*x)*Integer.read (place x t c r g) q11d1+
    (-g*x^2)*Integer.read (place x t c r g) q11d0+
    (-240+66*g-4*g^2)*Integer.read (place x t c r g) q12d2+
    (-360*x+60*g*x-6*r*x-2*g^2*x)*Integer.read (place x t c r g) q12d1+
    (-240*x^2+20*g*x^2)*Integer.read (place x t c r g) q12d0+
    (-14+g+6*t)*Integer.read (place x t c r g) q13d2+
    (-2+3*t)*Integer.read (place x t c r g) q14d2+
    (-126+36*c+8*g+18*r+12*g*t+18*t^2)*Integer.read (place x t c r g) q15d2+
    (1+3*c+4*t+3*t^2)*Integer.read (place x t c r g) q16d2+
    (24-54*c-2*g-2*r-168*t+4*c*g+4*c*r+12*c*t+12*g*t+12*r*t+36*t^2)*Integer.read (place x t c r g) q17d2=0 := by
  have v := exact_zero (place x t c r g) valid_e2 check_e2
  simp only [we2,pairing,read_pe4d0,read_pe9d0,read_pe10d0,read_pe10d1,read_pe11d0,read_pe11d1,read_pe11d2,read_pe12d0,read_pe12d1,read_pe12d2,read_pe13d0,read_pe14d0,read_pe15d0,read_pe16d0,read_pe17d0,add_zero] at v
  linear_combination v

def we3 : List (IP × IP) := [(pe4d0,q4d3),(pe9d0,q9d3),(pe10d0,q10d3),(pe10d1,q10d2),(pe11d0,q11d3),(pe11d1,q11d2),(pe11d2,q11d1),(pe12d0,q12d3),(pe12d1,q12d2),(pe12d2,q12d1),(pe12d3,q12d0),(pe13d0,q13d3),(pe14d0,q14d3),(pe15d0,q15d3),(pe16d0,q16d3),(pe17d0,q17d3)]

theorem valid_e3 : admissible we3=true := by
  simp only [we3,admissible,ok_pe4d0,ok_q4d3,ok_pe9d0,ok_q9d3,ok_pe10d0,ok_q10d3,ok_pe10d1,ok_q10d2,ok_pe11d0,ok_q11d3,ok_pe11d1,ok_q11d2,ok_pe11d2,ok_q11d1,ok_pe12d0,ok_q12d3,ok_pe12d1,ok_q12d2,ok_pe12d2,ok_q12d1,ok_pe12d3,ok_q12d0,ok_pe13d0,ok_q13d3,ok_pe14d0,ok_q14d3,ok_pe15d0,ok_q15d3,ok_pe16d0,ok_q16d3,ok_pe17d0,ok_q17d3,Bool.true_and]

theorem check_e3 : collect 8 (blocks we3)=[] := by decide +kernel

theorem identity_e3 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q4d3+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q9d3+
    (-12)*Integer.read (place x t c r g) q10d3+
    (-6*x)*Integer.read (place x t c r g) q10d2+
    (-3*g)*Integer.read (place x t c r g) q11d3+
    (-3*g*x)*Integer.read (place x t c r g) q11d2+
    (-g*x^2)*Integer.read (place x t c r g) q11d1+
    (-240+66*g-4*g^2)*Integer.read (place x t c r g) q12d3+
    (-360*x+60*g*x-6*r*x-2*g^2*x)*Integer.read (place x t c r g) q12d2+
    (-240*x^2+20*g*x^2)*Integer.read (place x t c r g) q12d1+
    (-48*x^3)*Integer.read (place x t c r g) q12d0+
    (-14+g+6*t)*Integer.read (place x t c r g) q13d3+
    (-2+3*t)*Integer.read (place x t c r g) q14d3+
    (-126+36*c+8*g+18*r+12*g*t+18*t^2)*Integer.read (place x t c r g) q15d3+
    (1+3*c+4*t+3*t^2)*Integer.read (place x t c r g) q16d3+
    (24-54*c-2*g-2*r-168*t+4*c*g+4*c*r+12*c*t+12*g*t+12*r*t+36*t^2)*Integer.read (place x t c r g) q17d3=0 := by
  have v := exact_zero (place x t c r g) valid_e3 check_e3
  simp only [we3,pairing,read_pe4d0,read_pe9d0,read_pe10d0,read_pe10d1,read_pe11d0,read_pe11d1,read_pe11d2,read_pe12d0,read_pe12d1,read_pe12d2,read_pe12d3,read_pe13d0,read_pe14d0,read_pe15d0,read_pe16d0,read_pe17d0,add_zero] at v
  linear_combination v

def we4 : List (IP × IP) := [(pe4d0,q4d4),(pe9d0,q9d4),(pe10d0,q10d4),(pe10d1,q10d3),(pe11d0,q11d4),(pe11d1,q11d3),(pe11d2,q11d2),(pe12d0,q12d4),(pe12d1,q12d3),(pe12d2,q12d2),(pe12d3,q12d1),(pe13d0,q13d4),(pe14d0,q14d4),(pe15d0,q15d4),(pe16d0,q16d4),(pe17d0,q17d4)]

theorem valid_e4 : admissible we4=true := by
  simp only [we4,admissible,ok_pe4d0,ok_q4d4,ok_pe9d0,ok_q9d4,ok_pe10d0,ok_q10d4,ok_pe10d1,ok_q10d3,ok_pe11d0,ok_q11d4,ok_pe11d1,ok_q11d3,ok_pe11d2,ok_q11d2,ok_pe12d0,ok_q12d4,ok_pe12d1,ok_q12d3,ok_pe12d2,ok_q12d2,ok_pe12d3,ok_q12d1,ok_pe13d0,ok_q13d4,ok_pe14d0,ok_q14d4,ok_pe15d0,ok_q15d4,ok_pe16d0,ok_q16d4,ok_pe17d0,ok_q17d4,Bool.true_and]

theorem check_e4 : collect 8 (blocks we4)=[] := by decide +kernel

theorem identity_e4 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q4d4+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q9d4+
    (-12)*Integer.read (place x t c r g) q10d4+
    (-6*x)*Integer.read (place x t c r g) q10d3+
    (-3*g)*Integer.read (place x t c r g) q11d4+
    (-3*g*x)*Integer.read (place x t c r g) q11d3+
    (-g*x^2)*Integer.read (place x t c r g) q11d2+
    (-240+66*g-4*g^2)*Integer.read (place x t c r g) q12d4+
    (-360*x+60*g*x-6*r*x-2*g^2*x)*Integer.read (place x t c r g) q12d3+
    (-240*x^2+20*g*x^2)*Integer.read (place x t c r g) q12d2+
    (-48*x^3)*Integer.read (place x t c r g) q12d1+
    (-14+g+6*t)*Integer.read (place x t c r g) q13d4+
    (-2+3*t)*Integer.read (place x t c r g) q14d4+
    (-126+36*c+8*g+18*r+12*g*t+18*t^2)*Integer.read (place x t c r g) q15d4+
    (1+3*c+4*t+3*t^2)*Integer.read (place x t c r g) q16d4+
    (24-54*c-2*g-2*r-168*t+4*c*g+4*c*r+12*c*t+12*g*t+12*r*t+36*t^2)*Integer.read (place x t c r g) q17d4=0 := by
  have v := exact_zero (place x t c r g) valid_e4 check_e4
  simp only [we4,pairing,read_pe4d0,read_pe9d0,read_pe10d0,read_pe10d1,read_pe11d0,read_pe11d1,read_pe11d2,read_pe12d0,read_pe12d1,read_pe12d2,read_pe12d3,read_pe13d0,read_pe14d0,read_pe15d0,read_pe16d0,read_pe17d0,add_zero] at v
  linear_combination v

#print axioms check_e2
#print axioms identity_e2
#print axioms check_e3
#print axioms identity_e3
#print axioms check_e4
#print axioms identity_e4
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HQ
