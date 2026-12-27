import FirstPeakOcticRankHPRows
import FirstPeakOcticRankHPTable8
import FirstPeakOcticRankHPTable13
import FirstPeakOcticRankHPTable16
import FirstPeakOcticRankHPTable17
import FirstPeakOcticRankHPTable18
import FirstPeakOcticRankHPTable20
import FirstPeakOcticRankHPTable21
import FirstPeakOcticRankHPTable23
import FirstPeakOcticRankHPTable24
import FirstPeakOcticRankHPTable25

/-! Exact integer convolution in the e direction. The identity is split only by the power of the half-difference. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 72000000
set_option maxRecDepth 92000

variable {K : Type} [Field K]

def we6 : List (IP × IP) := [(pe4d0,q4d6),(pe9d0,q9d6),(pe10d0,q10d6),(pe10d1,q10d5),(pe11d2,q11d4),(pe12d2,q12d4),(pe12d3,q12d3),(pe13d0,q13d6),(pe14d0,q14d6),(pe15d0,q15d6),(pe16d0,q16d6),(pe17d0,q17d6)]

theorem valid_e6 : admissible we6=true := by
  simp only [we6,admissible,ok_pe4d0,ok_q4d6,ok_pe9d0,ok_q9d6,ok_pe10d0,ok_q10d6,ok_pe10d1,ok_q10d5,ok_pe11d2,ok_q11d4,ok_pe12d2,ok_q12d4,ok_pe12d3,ok_q12d3,ok_pe13d0,ok_q13d6,ok_pe14d0,ok_q14d6,ok_pe15d0,ok_q15d6,ok_pe16d0,ok_q16d6,ok_pe17d0,ok_q17d6,Bool.true_and]

theorem check_e6 : collect 8 (blocks we6)=[] := by decide +kernel

theorem identity_e6 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q4d6+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q9d6+
    (-240)*Integer.read (place x t c r g) q10d6+
    (-120*x)*Integer.read (place x t c r g) q10d5+
    (-60*g*x^2)*Integer.read (place x t c r g) q11d4+
    (-4800*x^2+800*g*x^2)*Integer.read (place x t c r g) q12d4+
    (-960*x^3)*Integer.read (place x t c r g) q12d3+
    (-5400+540*g+1080*t-g^3)*Integer.read (place x t c r g) q13d6+
    (-360+40*g+180*t-g^2+3*r^2-g^2*t)*Integer.read (place x t c r g) q14d6+
    (-5400+720*c+1080*r-1440*t+84*g^2+720*g*t-36*r^2+360*t^2-4*g^3-6*g^2*r-36*g^2*t)*Integer.read (place x t c r g) q15d6+
    (-972+540*c+126*g+288*r-36*c*r-4*g^2-18*g*r+252*g*t-18*r^2+540*t^2-3*c*g^2-18*g^2*t-18*g*r*t-54*g*t^2)*Integer.read (place x t c r g) q16d6+
    (10320-2280*c-1914*g-1680*r-11760*t+240*c*g+60*c*r+240*c*t+112*g^2+204*g*r+1332*g*t+60*r^2+720*r*t+1440*t^2-6*c*g^2-2*g^3-6*g^2*r-36*g^2*t-4*g*r^2-36*g*r*t-54*g*t^2)*Integer.read (place x t c r g) q17d6=0 := by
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
    (-120*x)*Integer.read (place x t c r g) q10d6+
    (-960*x^3)*Integer.read (place x t c r g) q12d4+
    (-5400+540*g+1080*t-g^3)*Integer.read (place x t c r g) q13d7+
    (-360+40*g+180*t-g^2+3*r^2-g^2*t)*Integer.read (place x t c r g) q14d7+
    (-5400+720*c+1080*r-1440*t+84*g^2+720*g*t-36*r^2+360*t^2-4*g^3-6*g^2*r-36*g^2*t)*Integer.read (place x t c r g) q15d7+
    (-972+540*c+126*g+288*r-36*c*r-4*g^2-18*g*r+252*g*t-18*r^2+540*t^2-3*c*g^2-18*g^2*t-18*g*r*t-54*g*t^2)*Integer.read (place x t c r g) q16d7+
    (10320-2280*c-1914*g-1680*r-11760*t+240*c*g+60*c*r+240*c*t+112*g^2+204*g*r+1332*g*t+60*r^2+720*r*t+1440*t^2-6*c*g^2-2*g^3-6*g^2*r-36*g^2*t-4*g*r^2-36*g*r*t-54*g*t^2)*Integer.read (place x t c r g) q17d7=0 := by
  have v := exact_zero (place x t c r g) valid_e7 check_e7
  simp only [we7,pairing,read_pe4d0,read_pe9d0,read_pe10d1,read_pe12d3,read_pe13d0,read_pe14d0,read_pe15d0,read_pe16d0,read_pe17d0,add_zero] at v
  linear_combination v

#print axioms check_e6
#print axioms identity_e6
#print axioms check_e7
#print axioms identity_e7
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
