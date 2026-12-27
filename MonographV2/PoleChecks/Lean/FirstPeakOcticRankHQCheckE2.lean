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

def we5 : List (IP × IP) := [(pe4d0,q4d5),(pe9d0,q9d5),(pe10d0,q10d5),(pe10d1,q10d4),(pe11d1,q11d4),(pe11d2,q11d3),(pe12d1,q12d4),(pe12d2,q12d3),(pe12d3,q12d2),(pe13d0,q13d5),(pe14d0,q14d5),(pe15d0,q15d5),(pe16d0,q16d5),(pe17d0,q17d5)]

theorem valid_e5 : admissible we5=true := by
  simp only [we5,admissible,ok_pe4d0,ok_q4d5,ok_pe9d0,ok_q9d5,ok_pe10d0,ok_q10d5,ok_pe10d1,ok_q10d4,ok_pe11d1,ok_q11d4,ok_pe11d2,ok_q11d3,ok_pe12d1,ok_q12d4,ok_pe12d2,ok_q12d3,ok_pe12d3,ok_q12d2,ok_pe13d0,ok_q13d5,ok_pe14d0,ok_q14d5,ok_pe15d0,ok_q15d5,ok_pe16d0,ok_q16d5,ok_pe17d0,ok_q17d5,Bool.true_and]

theorem check_e5 : collect 8 (blocks we5)=[] := by decide +kernel

theorem identity_e5 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q4d5+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q9d5+
    (-12)*Integer.read (place x t c r g) q10d5+
    (-6*x)*Integer.read (place x t c r g) q10d4+
    (-3*g*x)*Integer.read (place x t c r g) q11d4+
    (-g*x^2)*Integer.read (place x t c r g) q11d3+
    (-360*x+60*g*x-6*r*x-2*g^2*x)*Integer.read (place x t c r g) q12d4+
    (-240*x^2+20*g*x^2)*Integer.read (place x t c r g) q12d3+
    (-48*x^3)*Integer.read (place x t c r g) q12d2+
    (-14+g+6*t)*Integer.read (place x t c r g) q13d5+
    (-2+3*t)*Integer.read (place x t c r g) q14d5+
    (-126+36*c+8*g+18*r+12*g*t+18*t^2)*Integer.read (place x t c r g) q15d5+
    (1+3*c+4*t+3*t^2)*Integer.read (place x t c r g) q16d5+
    (24-54*c-2*g-2*r-168*t+4*c*g+4*c*r+12*c*t+12*g*t+12*r*t+36*t^2)*Integer.read (place x t c r g) q17d5=0 := by
  have v := exact_zero (place x t c r g) valid_e5 check_e5
  simp only [we5,pairing,read_pe4d0,read_pe9d0,read_pe10d0,read_pe10d1,read_pe11d1,read_pe11d2,read_pe12d1,read_pe12d2,read_pe12d3,read_pe13d0,read_pe14d0,read_pe15d0,read_pe16d0,read_pe17d0,add_zero] at v
  linear_combination v

def we6 : List (IP × IP) := [(pe4d0,q4d6),(pe9d0,q9d6),(pe10d0,q10d6),(pe10d1,q10d5),(pe11d2,q11d4),(pe12d2,q12d4),(pe12d3,q12d3),(pe13d0,q13d6),(pe14d0,q14d6),(pe15d0,q15d6),(pe16d0,q16d6),(pe17d0,q17d6)]

theorem valid_e6 : admissible we6=true := by
  simp only [we6,admissible,ok_pe4d0,ok_q4d6,ok_pe9d0,ok_q9d6,ok_pe10d0,ok_q10d6,ok_pe10d1,ok_q10d5,ok_pe11d2,ok_q11d4,ok_pe12d2,ok_q12d4,ok_pe12d3,ok_q12d3,ok_pe13d0,ok_q13d6,ok_pe14d0,ok_q14d6,ok_pe15d0,ok_q15d6,ok_pe16d0,ok_q16d6,ok_pe17d0,ok_q17d6,Bool.true_and]

theorem check_e6 : collect 8 (blocks we6)=[] := by decide +kernel

theorem identity_e6 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q4d6+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q9d6+
    (-12)*Integer.read (place x t c r g) q10d6+
    (-6*x)*Integer.read (place x t c r g) q10d5+
    (-g*x^2)*Integer.read (place x t c r g) q11d4+
    (-240*x^2+20*g*x^2)*Integer.read (place x t c r g) q12d4+
    (-48*x^3)*Integer.read (place x t c r g) q12d3+
    (-14+g+6*t)*Integer.read (place x t c r g) q13d6+
    (-2+3*t)*Integer.read (place x t c r g) q14d6+
    (-126+36*c+8*g+18*r+12*g*t+18*t^2)*Integer.read (place x t c r g) q15d6+
    (1+3*c+4*t+3*t^2)*Integer.read (place x t c r g) q16d6+
    (24-54*c-2*g-2*r-168*t+4*c*g+4*c*r+12*c*t+12*g*t+12*r*t+36*t^2)*Integer.read (place x t c r g) q17d6=0 := by
  have v := exact_zero (place x t c r g) valid_e6 check_e6
  simp only [we6,pairing,read_pe4d0,read_pe9d0,read_pe10d0,read_pe10d1,read_pe11d2,read_pe12d2,read_pe12d3,read_pe13d0,read_pe14d0,read_pe15d0,read_pe16d0,read_pe17d0,add_zero] at v
  linear_combination v

def we7 : List (IP × IP) := [(pe4d0,q4d7),(pe9d0,q9d7),(pe10d1,q10d6),(pe12d3,q12d4),(pe13d0,q13d7),(pe14d0,q14d7),(pe15d0,q15d7),(pe16d0,q16d7),(pe17d0,q17d7)]

theorem valid_e7 : admissible we7=true := by
  simp only [we7,admissible,ok_pe4d0,ok_q4d7,ok_pe9d0,ok_q9d7,ok_pe10d1,ok_q10d6,ok_pe12d3,ok_q12d4,ok_pe13d0,ok_q13d7,ok_pe14d0,ok_q14d7,ok_pe15d0,ok_q15d7,ok_pe16d0,ok_q16d7,ok_pe17d0,ok_q17d7,Bool.true_and]

theorem check_e7 : collect 8 (blocks we7)=[] := by decide +kernel

theorem identity_e7 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q4d7+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q9d7+
    (-6*x)*Integer.read (place x t c r g) q10d6+
    (-48*x^3)*Integer.read (place x t c r g) q12d4+
    (-14+g+6*t)*Integer.read (place x t c r g) q13d7+
    (-2+3*t)*Integer.read (place x t c r g) q14d7+
    (-126+36*c+8*g+18*r+12*g*t+18*t^2)*Integer.read (place x t c r g) q15d7+
    (1+3*c+4*t+3*t^2)*Integer.read (place x t c r g) q16d7+
    (24-54*c-2*g-2*r-168*t+4*c*g+4*c*r+12*c*t+12*g*t+12*r*t+36*t^2)*Integer.read (place x t c r g) q17d7=0 := by
  have v := exact_zero (place x t c r g) valid_e7 check_e7
  simp only [we7,pairing,read_pe4d0,read_pe9d0,read_pe10d1,read_pe12d3,read_pe13d0,read_pe14d0,read_pe15d0,read_pe16d0,read_pe17d0,add_zero] at v
  linear_combination v

#print axioms check_e5
#print axioms identity_e5
#print axioms check_e6
#print axioms identity_e6
#print axioms check_e7
#print axioms identity_e7
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HQ
