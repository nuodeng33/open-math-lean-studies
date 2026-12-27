import FirstPeakOcticRankHQRows
import FirstPeakOcticRankHQTable1
import FirstPeakOcticRankHQTable2
import FirstPeakOcticRankHQTable3
import FirstPeakOcticRankHQTable4
import FirstPeakOcticRankHQTable5

/-! Exact integer convolution in the h direction. The identity is split only by the power of the half-difference. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HQ
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 72000000
set_option maxRecDepth 92000

variable {K : Type} [Field K]

def wh0 : List (IP × IP) := [(ph3d0,q3d0),(ph8d0,q8d0),(ph10d0,q10d0),(ph12d0,q12d0),(ph13d0,q13d0),(ph15d0,q15d0),(ph17d0,q17d0)]

theorem valid_h0 : admissible wh0=true := by
  simp only [wh0,admissible,ok_ph3d0,ok_q3d0,ok_ph8d0,ok_q8d0,ok_ph10d0,ok_q10d0,ok_ph12d0,ok_q12d0,ok_ph13d0,ok_q13d0,ok_ph15d0,ok_q15d0,ok_ph17d0,ok_q17d0,Bool.true_and]

theorem check_h0 : collect 8 (blocks wh0)=[] := by decide +kernel

theorem identity_h0 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q3d0+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q8d0+
    (-6)*Integer.read (place x t c r g) q10d0+
    (-240+22*g)*Integer.read (place x t c r g) q12d0+
    (-2+3*t)*Integer.read (place x t c r g) q13d0+
    (6+18*c+24*t+18*t^2)*Integer.read (place x t c r g) q15d0+
    (-2-10*c-20*t+12*c*t+24*t^2+2*t^3)*Integer.read (place x t c r g) q17d0=0 := by
  have v := exact_zero (place x t c r g) valid_h0 check_h0
  simp only [wh0,pairing,read_ph3d0,read_ph8d0,read_ph10d0,read_ph12d0,read_ph13d0,read_ph15d0,read_ph17d0,add_zero] at v
  linear_combination v

def wh1 : List (IP × IP) := [(ph3d0,q3d1),(ph8d0,q8d1),(ph10d0,q10d1),(ph10d1,q10d0),(ph12d0,q12d1),(ph12d1,q12d0),(ph13d0,q13d1),(ph13d1,q13d0),(ph15d0,q15d1),(ph15d1,q15d0),(ph17d0,q17d1),(ph17d1,q17d0)]

theorem valid_h1 : admissible wh1=true := by
  simp only [wh1,admissible,ok_ph3d0,ok_q3d1,ok_ph8d0,ok_q8d1,ok_ph10d0,ok_q10d1,ok_ph10d1,ok_q10d0,ok_ph12d0,ok_q12d1,ok_ph12d1,ok_q12d0,ok_ph13d0,ok_q13d1,ok_ph13d1,ok_q13d0,ok_ph15d0,ok_q15d1,ok_ph15d1,ok_q15d0,ok_ph17d0,ok_q17d1,ok_ph17d1,ok_q17d0,Bool.true_and]

theorem check_h1 : collect 8 (blocks wh1)=[] := by decide +kernel

theorem identity_h1 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q3d1+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q8d1+
    (-6)*Integer.read (place x t c r g) q10d1+
    (-6*x)*Integer.read (place x t c r g) q10d0+
    (-240+22*g)*Integer.read (place x t c r g) q12d1+
    (-480*x+30*g*x-6*r*x)*Integer.read (place x t c r g) q12d0+
    (-2+3*t)*Integer.read (place x t c r g) q13d1+
    (-2*x-c*x)*Integer.read (place x t c r g) q13d0+
    (6+18*c+24*t+18*t^2)*Integer.read (place x t c r g) q15d1+
    (3*x+12*c*x+18*t*x+9*t^2*x)*Integer.read (place x t c r g) q15d0+
    (-2-10*c-20*t+12*c*t+24*t^2+2*t^3)*Integer.read (place x t c r g) q17d1+
    (-x-6*c*x-14*t*x+4*c*t*x+9*t^2*x)*Integer.read (place x t c r g) q17d0=0 := by
  have v := exact_zero (place x t c r g) valid_h1 check_h1
  simp only [wh1,pairing,read_ph3d0,read_ph8d0,read_ph10d0,read_ph10d1,read_ph12d0,read_ph12d1,read_ph13d0,read_ph13d1,read_ph15d0,read_ph15d1,read_ph17d0,read_ph17d1,add_zero] at v
  linear_combination v

def wh2 : List (IP × IP) := [(ph10d0,q10d2),(ph10d1,q10d1),(ph10d2,q10d0),(ph12d0,q12d2),(ph12d1,q12d1),(ph12d2,q12d0),(ph13d0,q13d2),(ph13d1,q13d1),(ph15d0,q15d2),(ph15d1,q15d1),(ph17d0,q17d2),(ph17d1,q17d1)]

theorem valid_h2 : admissible wh2=true := by
  simp only [wh2,admissible,ok_ph10d0,ok_q10d2,ok_ph10d1,ok_q10d1,ok_ph10d2,ok_q10d0,ok_ph12d0,ok_q12d2,ok_ph12d1,ok_q12d1,ok_ph12d2,ok_q12d0,ok_ph13d0,ok_q13d2,ok_ph13d1,ok_q13d1,ok_ph15d0,ok_q15d2,ok_ph15d1,ok_q15d1,ok_ph17d0,ok_q17d2,ok_ph17d1,ok_q17d1,Bool.true_and]

theorem check_h2 : collect 8 (blocks wh2)=[] := by decide +kernel

theorem identity_h2 (x t c r g : K) :
    (-6)*Integer.read (place x t c r g) q10d2+
    (-6*x)*Integer.read (place x t c r g) q10d1+
    (-x^2)*Integer.read (place x t c r g) q10d0+
    (-240+22*g)*Integer.read (place x t c r g) q12d2+
    (-480*x+30*g*x-6*r*x)*Integer.read (place x t c r g) q12d1+
    (-420*x^2+15*g*x^2-3*r*x^2)*Integer.read (place x t c r g) q12d0+
    (-2+3*t)*Integer.read (place x t c r g) q13d2+
    (-2*x-c*x)*Integer.read (place x t c r g) q13d1+
    (6+18*c+24*t+18*t^2)*Integer.read (place x t c r g) q15d2+
    (3*x+12*c*x+18*t*x+9*t^2*x)*Integer.read (place x t c r g) q15d1+
    (-2-10*c-20*t+12*c*t+24*t^2+2*t^3)*Integer.read (place x t c r g) q17d2+
    (-x-6*c*x-14*t*x+4*c*t*x+9*t^2*x)*Integer.read (place x t c r g) q17d1=0 := by
  have v := exact_zero (place x t c r g) valid_h2 check_h2
  simp only [wh2,pairing,read_ph10d0,read_ph10d1,read_ph10d2,read_ph12d0,read_ph12d1,read_ph12d2,read_ph13d0,read_ph13d1,read_ph15d0,read_ph15d1,read_ph17d0,read_ph17d1,add_zero] at v
  linear_combination v

#print axioms check_h0
#print axioms identity_h0
#print axioms check_h1
#print axioms identity_h1
#print axioms check_h2
#print axioms identity_h2
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HQ
