import FirstPeakOcticRankHPRows
import FirstPeakOcticRankHPTable7
import FirstPeakOcticRankHPTable12
import FirstPeakOcticRankHPTable14
import FirstPeakOcticRankHPTable13
import FirstPeakOcticRankHPTable17
import FirstPeakOcticRankHPTable16
import FirstPeakOcticRankHPTable18
import FirstPeakOcticRankHPTable19
import FirstPeakOcticRankHPTable20
import FirstPeakOcticRankHPTable22
import FirstPeakOcticRankHPTable23
import FirstPeakOcticRankHPTable24

/-! Exact integer convolution in the e direction. The identity is split only by the power of the half-difference. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 72000000
set_option maxRecDepth 92000

variable {K : Type} [Field K]

def we1 : List (IP × IP) := [(pe4d0,q4d1),(pe9d0,q9d1),(pe10d0,q10d1),(pe10d1,q10d0),(pe11d0,q11d1),(pe11d1,q11d0),(pe12d0,q12d1),(pe12d1,q12d0),(pe13d0,q13d1),(pe14d0,q14d1),(pe15d0,q15d1),(pe16d0,q16d1),(pe17d0,q17d1)]

theorem valid_e1 : admissible we1=true := by
  simp only [we1,admissible,ok_pe4d0,ok_q4d1,ok_pe9d0,ok_q9d1,ok_pe10d0,ok_q10d1,ok_pe10d1,ok_q10d0,ok_pe11d0,ok_q11d1,ok_pe11d1,ok_q11d0,ok_pe12d0,ok_q12d1,ok_pe12d1,ok_q12d0,ok_pe13d0,ok_q13d1,ok_pe14d0,ok_q14d1,ok_pe15d0,ok_q15d1,ok_pe16d0,ok_q16d1,ok_pe17d0,ok_q17d1,Bool.true_and]

theorem check_e1 : collect 8 (blocks we1)=[] := by decide +kernel

theorem identity_e1 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q4d1+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q9d1+
    (-240)*Integer.read (place x t c r g) q10d1+
    (-120*x)*Integer.read (place x t c r g) q10d0+
    (-180*g+g^3)*Integer.read (place x t c r g) q11d1+
    (-180*g*x)*Integer.read (place x t c r g) q11d0+
    (-4800+2520*g-240*g^2+6*g^3)*Integer.read (place x t c r g) q12d1+
    (-7200*x+2400*g*x-120*r*x-120*g^2*x)*Integer.read (place x t c r g) q12d0+
    (-5400+540*g+1080*t-g^3)*Integer.read (place x t c r g) q13d1+
    (-360+40*g+180*t-g^2+3*r^2-g^2*t)*Integer.read (place x t c r g) q14d1+
    (-5400+720*c+1080*r-1440*t+84*g^2+720*g*t-36*r^2+360*t^2-4*g^3-6*g^2*r-36*g^2*t)*Integer.read (place x t c r g) q15d1+
    (-972+540*c+126*g+288*r-36*c*r-4*g^2-18*g*r+252*g*t-18*r^2+540*t^2-3*c*g^2-18*g^2*t-18*g*r*t-54*g*t^2)*Integer.read (place x t c r g) q16d1+
    (10320-2280*c-1914*g-1680*r-11760*t+240*c*g+60*c*r+240*c*t+112*g^2+204*g*r+1332*g*t+60*r^2+720*r*t+1440*t^2-6*c*g^2-2*g^3-6*g^2*r-36*g^2*t-4*g*r^2-36*g*r*t-54*g*t^2)*Integer.read (place x t c r g) q17d1=0 := by
  have v := exact_zero (place x t c r g) valid_e1 check_e1
  simp only [we1,pairing,read_pe4d0,read_pe9d0,read_pe10d0,read_pe10d1,read_pe11d0,read_pe11d1,read_pe12d0,read_pe12d1,read_pe13d0,read_pe14d0,read_pe15d0,read_pe16d0,read_pe17d0,add_zero] at v
  linear_combination v

#print axioms check_e1
#print axioms identity_e1
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
