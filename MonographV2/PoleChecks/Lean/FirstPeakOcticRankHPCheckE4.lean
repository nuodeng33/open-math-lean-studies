import FirstPeakOcticRankHPRows
import FirstPeakOcticRankHPTable8
import FirstPeakOcticRankHPTable12
import FirstPeakOcticRankHPTable16
import FirstPeakOcticRankHPTable15
import FirstPeakOcticRankHPTable17
import FirstPeakOcticRankHPTable18
import FirstPeakOcticRankHPTable19
import FirstPeakOcticRankHPTable21
import FirstPeakOcticRankHPTable22
import FirstPeakOcticRankHPTable23
import FirstPeakOcticRankHPTable24
import FirstPeakOcticRankHPTable13
import FirstPeakOcticRankHPTable20
import FirstPeakOcticRankHPTable25

/-! Exact integer convolution in the e direction. The identity is split only by the power of the half-difference. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 72000000
set_option maxRecDepth 92000

variable {K : Type} [Field K]

def we4 : List (IP × IP) := [(pe4d0,q4d4),(pe9d0,q9d4),(pe10d0,q10d4),(pe10d1,q10d3),(pe11d0,q11d4),(pe11d1,q11d3),(pe11d2,q11d2),(pe12d0,q12d4),(pe12d1,q12d3),(pe12d2,q12d2),(pe12d3,q12d1),(pe13d0,q13d4),(pe14d0,q14d4),(pe15d0,q15d4),(pe16d0,q16d4),(pe17d0,q17d4)]

theorem valid_e4 : admissible we4=true := by
  simp only [we4,admissible,ok_pe4d0,ok_q4d4,ok_pe9d0,ok_q9d4,ok_pe10d0,ok_q10d4,ok_pe10d1,ok_q10d3,ok_pe11d0,ok_q11d4,ok_pe11d1,ok_q11d3,ok_pe11d2,ok_q11d2,ok_pe12d0,ok_q12d4,ok_pe12d1,ok_q12d3,ok_pe12d2,ok_q12d2,ok_pe12d3,ok_q12d1,ok_pe13d0,ok_q13d4,ok_pe14d0,ok_q14d4,ok_pe15d0,ok_q15d4,ok_pe16d0,ok_q16d4,ok_pe17d0,ok_q17d4,Bool.true_and]

theorem check_e4 : collect 8 (blocks we4)=[] := by decide +kernel

theorem identity_e4 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q4d4+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q9d4+
    (-240)*Integer.read (place x t c r g) q10d4+
    (-120*x)*Integer.read (place x t c r g) q10d3+
    (-180*g+g^3)*Integer.read (place x t c r g) q11d4+
    (-180*g*x)*Integer.read (place x t c r g) q11d3+
    (-60*g*x^2)*Integer.read (place x t c r g) q11d2+
    (-4800+2520*g-240*g^2+6*g^3)*Integer.read (place x t c r g) q12d4+
    (-7200*x+2400*g*x-120*r*x-120*g^2*x)*Integer.read (place x t c r g) q12d3+
    (-4800*x^2+800*g*x^2)*Integer.read (place x t c r g) q12d2+
    (-960*x^3)*Integer.read (place x t c r g) q12d1+
    (-5400+540*g+1080*t-g^3)*Integer.read (place x t c r g) q13d4+
    (-360+40*g+180*t-g^2+3*r^2-g^2*t)*Integer.read (place x t c r g) q14d4+
    (-5400+720*c+1080*r-1440*t+84*g^2+720*g*t-36*r^2+360*t^2-4*g^3-6*g^2*r-36*g^2*t)*Integer.read (place x t c r g) q15d4+
    (-972+540*c+126*g+288*r-36*c*r-4*g^2-18*g*r+252*g*t-18*r^2+540*t^2-3*c*g^2-18*g^2*t-18*g*r*t-54*g*t^2)*Integer.read (place x t c r g) q16d4+
    (10320-2280*c-1914*g-1680*r-11760*t+240*c*g+60*c*r+240*c*t+112*g^2+204*g*r+1332*g*t+60*r^2+720*r*t+1440*t^2-6*c*g^2-2*g^3-6*g^2*r-36*g^2*t-4*g*r^2-36*g*r*t-54*g*t^2)*Integer.read (place x t c r g) q17d4=0 := by
  have v := exact_zero (place x t c r g) valid_e4 check_e4
  simp only [we4,pairing,read_pe4d0,read_pe9d0,read_pe10d0,read_pe10d1,read_pe11d0,read_pe11d1,read_pe11d2,read_pe12d0,read_pe12d1,read_pe12d2,read_pe12d3,read_pe13d0,read_pe14d0,read_pe15d0,read_pe16d0,read_pe17d0,add_zero] at v
  linear_combination v

def we5 : List (IP × IP) := [(pe4d0,q4d5),(pe9d0,q9d5),(pe10d0,q10d5),(pe10d1,q10d4),(pe11d1,q11d4),(pe11d2,q11d3),(pe12d1,q12d4),(pe12d2,q12d3),(pe12d3,q12d2),(pe13d0,q13d5),(pe14d0,q14d5),(pe15d0,q15d5),(pe16d0,q16d5),(pe17d0,q17d5)]

theorem valid_e5 : admissible we5=true := by
  simp only [we5,admissible,ok_pe4d0,ok_q4d5,ok_pe9d0,ok_q9d5,ok_pe10d0,ok_q10d5,ok_pe10d1,ok_q10d4,ok_pe11d1,ok_q11d4,ok_pe11d2,ok_q11d3,ok_pe12d1,ok_q12d4,ok_pe12d2,ok_q12d3,ok_pe12d3,ok_q12d2,ok_pe13d0,ok_q13d5,ok_pe14d0,ok_q14d5,ok_pe15d0,ok_q15d5,ok_pe16d0,ok_q16d5,ok_pe17d0,ok_q17d5,Bool.true_and]

theorem check_e5 : collect 8 (blocks we5)=[] := by decide +kernel

theorem identity_e5 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q4d5+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q9d5+
    (-240)*Integer.read (place x t c r g) q10d5+
    (-120*x)*Integer.read (place x t c r g) q10d4+
    (-180*g*x)*Integer.read (place x t c r g) q11d4+
    (-60*g*x^2)*Integer.read (place x t c r g) q11d3+
    (-7200*x+2400*g*x-120*r*x-120*g^2*x)*Integer.read (place x t c r g) q12d4+
    (-4800*x^2+800*g*x^2)*Integer.read (place x t c r g) q12d3+
    (-960*x^3)*Integer.read (place x t c r g) q12d2+
    (-5400+540*g+1080*t-g^3)*Integer.read (place x t c r g) q13d5+
    (-360+40*g+180*t-g^2+3*r^2-g^2*t)*Integer.read (place x t c r g) q14d5+
    (-5400+720*c+1080*r-1440*t+84*g^2+720*g*t-36*r^2+360*t^2-4*g^3-6*g^2*r-36*g^2*t)*Integer.read (place x t c r g) q15d5+
    (-972+540*c+126*g+288*r-36*c*r-4*g^2-18*g*r+252*g*t-18*r^2+540*t^2-3*c*g^2-18*g^2*t-18*g*r*t-54*g*t^2)*Integer.read (place x t c r g) q16d5+
    (10320-2280*c-1914*g-1680*r-11760*t+240*c*g+60*c*r+240*c*t+112*g^2+204*g*r+1332*g*t+60*r^2+720*r*t+1440*t^2-6*c*g^2-2*g^3-6*g^2*r-36*g^2*t-4*g*r^2-36*g*r*t-54*g*t^2)*Integer.read (place x t c r g) q17d5=0 := by
  have v := exact_zero (place x t c r g) valid_e5 check_e5
  simp only [we5,pairing,read_pe4d0,read_pe9d0,read_pe10d0,read_pe10d1,read_pe11d1,read_pe11d2,read_pe12d1,read_pe12d2,read_pe12d3,read_pe13d0,read_pe14d0,read_pe15d0,read_pe16d0,read_pe17d0,add_zero] at v
  linear_combination v

#print axioms check_e4
#print axioms identity_e4
#print axioms check_e5
#print axioms identity_e5
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
