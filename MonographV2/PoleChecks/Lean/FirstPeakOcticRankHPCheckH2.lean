import FirstPeakOcticRankHPRows
import FirstPeakOcticRankHPTable15
import FirstPeakOcticRankHPTable14
import FirstPeakOcticRankHPTable18
import FirstPeakOcticRankHPTable19
import FirstPeakOcticRankHPTable22
import FirstPeakOcticRankHPTable24
import FirstPeakOcticRankHPTable16
import FirstPeakOcticRankHPTable20
import FirstPeakOcticRankHPTable25
import FirstPeakOcticRankHPTable23

/-! Exact integer convolution in the h direction. The identity is split only by the power of the half-difference. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 72000000
set_option maxRecDepth 92000

variable {K : Type} [Field K]

def wh3 : List (IP × IP) := [(ph10d0,q10d3),(ph10d1,q10d2),(ph10d2,q10d1),(ph12d0,q12d3),(ph12d1,q12d2),(ph12d2,q12d1),(ph12d3,q12d0),(ph13d0,q13d3),(ph13d1,q13d2),(ph15d0,q15d3),(ph15d1,q15d2),(ph17d0,q17d3),(ph17d1,q17d2)]

theorem valid_h3 : admissible wh3=true := by
  simp only [wh3,admissible,ok_ph10d0,ok_q10d3,ok_ph10d1,ok_q10d2,ok_ph10d2,ok_q10d1,ok_ph12d0,ok_q12d3,ok_ph12d1,ok_q12d2,ok_ph12d2,ok_q12d1,ok_ph12d3,ok_q12d0,ok_ph13d0,ok_q13d3,ok_ph13d1,ok_q13d2,ok_ph15d0,ok_q15d3,ok_ph15d1,ok_q15d2,ok_ph17d0,ok_q17d3,ok_ph17d1,ok_q17d2,Bool.true_and]

theorem check_h3 : collect 8 (blocks wh3)=[] := by decide +kernel

theorem identity_h3 (x t c r g : K) :
    (-6)*Integer.read (place x t c r g) q10d3+
    (-6*x)*Integer.read (place x t c r g) q10d2+
    (-x^2)*Integer.read (place x t c r g) q10d1+
    (-240+22*g)*Integer.read (place x t c r g) q12d3+
    (-480*x+30*g*x-6*r*x)*Integer.read (place x t c r g) q12d2+
    (-420*x^2+15*g*x^2-3*r*x^2)*Integer.read (place x t c r g) q12d1+
    (-168*x^3+3*g*x^3)*Integer.read (place x t c r g) q12d0+
    (-18+27*t)*Integer.read (place x t c r g) q13d3+
    (-18*x-9*c*x)*Integer.read (place x t c r g) q13d2+
    (6+18*c+24*t+18*t^2)*Integer.read (place x t c r g) q15d3+
    (3*x+12*c*x+18*t*x+9*t^2*x)*Integer.read (place x t c r g) q15d2+
    (-2-10*c-20*t+12*c*t+24*t^2+2*t^3)*Integer.read (place x t c r g) q17d3+
    (-x-6*c*x-14*t*x+4*c*t*x+9*t^2*x)*Integer.read (place x t c r g) q17d2=0 := by
  have v := exact_zero (place x t c r g) valid_h3 check_h3
  simp only [wh3,pairing,read_ph10d0,read_ph10d1,read_ph10d2,read_ph12d0,read_ph12d1,read_ph12d2,read_ph12d3,read_ph13d0,read_ph13d1,read_ph15d0,read_ph15d1,read_ph17d0,read_ph17d1,add_zero] at v
  linear_combination v

def wh4 : List (IP × IP) := [(ph10d0,q10d4),(ph10d1,q10d3),(ph10d2,q10d2),(ph12d0,q12d4),(ph12d1,q12d3),(ph12d2,q12d2),(ph12d3,q12d1),(ph12d4,q12d0),(ph13d0,q13d4),(ph13d1,q13d3),(ph15d0,q15d4),(ph15d1,q15d3),(ph17d0,q17d4),(ph17d1,q17d3)]

theorem valid_h4 : admissible wh4=true := by
  simp only [wh4,admissible,ok_ph10d0,ok_q10d4,ok_ph10d1,ok_q10d3,ok_ph10d2,ok_q10d2,ok_ph12d0,ok_q12d4,ok_ph12d1,ok_q12d3,ok_ph12d2,ok_q12d2,ok_ph12d3,ok_q12d1,ok_ph12d4,ok_q12d0,ok_ph13d0,ok_q13d4,ok_ph13d1,ok_q13d3,ok_ph15d0,ok_q15d4,ok_ph15d1,ok_q15d3,ok_ph17d0,ok_q17d4,ok_ph17d1,ok_q17d3,Bool.true_and]

theorem check_h4 : collect 8 (blocks wh4)=[] := by decide +kernel

theorem identity_h4 (x t c r g : K) :
    (-6)*Integer.read (place x t c r g) q10d4+
    (-6*x)*Integer.read (place x t c r g) q10d3+
    (-x^2)*Integer.read (place x t c r g) q10d2+
    (-240+22*g)*Integer.read (place x t c r g) q12d4+
    (-480*x+30*g*x-6*r*x)*Integer.read (place x t c r g) q12d3+
    (-420*x^2+15*g*x^2-3*r*x^2)*Integer.read (place x t c r g) q12d2+
    (-168*x^3+3*g*x^3)*Integer.read (place x t c r g) q12d1+
    (-24*x^4)*Integer.read (place x t c r g) q12d0+
    (-18+27*t)*Integer.read (place x t c r g) q13d4+
    (-18*x-9*c*x)*Integer.read (place x t c r g) q13d3+
    (6+18*c+24*t+18*t^2)*Integer.read (place x t c r g) q15d4+
    (3*x+12*c*x+18*t*x+9*t^2*x)*Integer.read (place x t c r g) q15d3+
    (-2-10*c-20*t+12*c*t+24*t^2+2*t^3)*Integer.read (place x t c r g) q17d4+
    (-x-6*c*x-14*t*x+4*c*t*x+9*t^2*x)*Integer.read (place x t c r g) q17d3=0 := by
  have v := exact_zero (place x t c r g) valid_h4 check_h4
  simp only [wh4,pairing,read_ph10d0,read_ph10d1,read_ph10d2,read_ph12d0,read_ph12d1,read_ph12d2,read_ph12d3,read_ph12d4,read_ph13d0,read_ph13d1,read_ph15d0,read_ph15d1,read_ph17d0,read_ph17d1,add_zero] at v
  linear_combination v

def wh5 : List (IP × IP) := [(ph10d0,q10d5),(ph10d1,q10d4),(ph10d2,q10d3),(ph12d1,q12d4),(ph12d2,q12d3),(ph12d3,q12d2),(ph12d4,q12d1),(ph13d0,q13d5),(ph13d1,q13d4),(ph15d0,q15d5),(ph15d1,q15d4),(ph17d0,q17d5),(ph17d1,q17d4)]

theorem valid_h5 : admissible wh5=true := by
  simp only [wh5,admissible,ok_ph10d0,ok_q10d5,ok_ph10d1,ok_q10d4,ok_ph10d2,ok_q10d3,ok_ph12d1,ok_q12d4,ok_ph12d2,ok_q12d3,ok_ph12d3,ok_q12d2,ok_ph12d4,ok_q12d1,ok_ph13d0,ok_q13d5,ok_ph13d1,ok_q13d4,ok_ph15d0,ok_q15d5,ok_ph15d1,ok_q15d4,ok_ph17d0,ok_q17d5,ok_ph17d1,ok_q17d4,Bool.true_and]

theorem check_h5 : collect 8 (blocks wh5)=[] := by decide +kernel

theorem identity_h5 (x t c r g : K) :
    (-6)*Integer.read (place x t c r g) q10d5+
    (-6*x)*Integer.read (place x t c r g) q10d4+
    (-x^2)*Integer.read (place x t c r g) q10d3+
    (-480*x+30*g*x-6*r*x)*Integer.read (place x t c r g) q12d4+
    (-420*x^2+15*g*x^2-3*r*x^2)*Integer.read (place x t c r g) q12d3+
    (-168*x^3+3*g*x^3)*Integer.read (place x t c r g) q12d2+
    (-24*x^4)*Integer.read (place x t c r g) q12d1+
    (-18+27*t)*Integer.read (place x t c r g) q13d5+
    (-18*x-9*c*x)*Integer.read (place x t c r g) q13d4+
    (6+18*c+24*t+18*t^2)*Integer.read (place x t c r g) q15d5+
    (3*x+12*c*x+18*t*x+9*t^2*x)*Integer.read (place x t c r g) q15d4+
    (-2-10*c-20*t+12*c*t+24*t^2+2*t^3)*Integer.read (place x t c r g) q17d5+
    (-x-6*c*x-14*t*x+4*c*t*x+9*t^2*x)*Integer.read (place x t c r g) q17d4=0 := by
  have v := exact_zero (place x t c r g) valid_h5 check_h5
  simp only [wh5,pairing,read_ph10d0,read_ph10d1,read_ph10d2,read_ph12d1,read_ph12d2,read_ph12d3,read_ph12d4,read_ph13d0,read_ph13d1,read_ph15d0,read_ph15d1,read_ph17d0,read_ph17d1,add_zero] at v
  linear_combination v

def wh6 : List (IP × IP) := [(ph10d0,q10d6),(ph10d1,q10d5),(ph10d2,q10d4),(ph12d2,q12d4),(ph12d3,q12d3),(ph12d4,q12d2),(ph13d0,q13d6),(ph13d1,q13d5),(ph15d0,q15d6),(ph15d1,q15d5),(ph17d0,q17d6),(ph17d1,q17d5)]

theorem valid_h6 : admissible wh6=true := by
  simp only [wh6,admissible,ok_ph10d0,ok_q10d6,ok_ph10d1,ok_q10d5,ok_ph10d2,ok_q10d4,ok_ph12d2,ok_q12d4,ok_ph12d3,ok_q12d3,ok_ph12d4,ok_q12d2,ok_ph13d0,ok_q13d6,ok_ph13d1,ok_q13d5,ok_ph15d0,ok_q15d6,ok_ph15d1,ok_q15d5,ok_ph17d0,ok_q17d6,ok_ph17d1,ok_q17d5,Bool.true_and]

theorem check_h6 : collect 8 (blocks wh6)=[] := by decide +kernel

theorem identity_h6 (x t c r g : K) :
    (-6)*Integer.read (place x t c r g) q10d6+
    (-6*x)*Integer.read (place x t c r g) q10d5+
    (-x^2)*Integer.read (place x t c r g) q10d4+
    (-420*x^2+15*g*x^2-3*r*x^2)*Integer.read (place x t c r g) q12d4+
    (-168*x^3+3*g*x^3)*Integer.read (place x t c r g) q12d3+
    (-24*x^4)*Integer.read (place x t c r g) q12d2+
    (-18+27*t)*Integer.read (place x t c r g) q13d6+
    (-18*x-9*c*x)*Integer.read (place x t c r g) q13d5+
    (6+18*c+24*t+18*t^2)*Integer.read (place x t c r g) q15d6+
    (3*x+12*c*x+18*t*x+9*t^2*x)*Integer.read (place x t c r g) q15d5+
    (-2-10*c-20*t+12*c*t+24*t^2+2*t^3)*Integer.read (place x t c r g) q17d6+
    (-x-6*c*x-14*t*x+4*c*t*x+9*t^2*x)*Integer.read (place x t c r g) q17d5=0 := by
  have v := exact_zero (place x t c r g) valid_h6 check_h6
  simp only [wh6,pairing,read_ph10d0,read_ph10d1,read_ph10d2,read_ph12d2,read_ph12d3,read_ph12d4,read_ph13d0,read_ph13d1,read_ph15d0,read_ph15d1,read_ph17d0,read_ph17d1,add_zero] at v
  linear_combination v

def wh7 : List (IP × IP) := [(ph10d1,q10d6),(ph10d2,q10d5),(ph12d3,q12d4),(ph12d4,q12d3),(ph13d0,q13d7),(ph13d1,q13d6),(ph15d0,q15d7),(ph15d1,q15d6),(ph17d0,q17d7),(ph17d1,q17d6)]

theorem valid_h7 : admissible wh7=true := by
  simp only [wh7,admissible,ok_ph10d1,ok_q10d6,ok_ph10d2,ok_q10d5,ok_ph12d3,ok_q12d4,ok_ph12d4,ok_q12d3,ok_ph13d0,ok_q13d7,ok_ph13d1,ok_q13d6,ok_ph15d0,ok_q15d7,ok_ph15d1,ok_q15d6,ok_ph17d0,ok_q17d7,ok_ph17d1,ok_q17d6,Bool.true_and]

theorem check_h7 : collect 8 (blocks wh7)=[] := by decide +kernel

theorem identity_h7 (x t c r g : K) :
    (-6*x)*Integer.read (place x t c r g) q10d6+
    (-x^2)*Integer.read (place x t c r g) q10d5+
    (-168*x^3+3*g*x^3)*Integer.read (place x t c r g) q12d4+
    (-24*x^4)*Integer.read (place x t c r g) q12d3+
    (-18+27*t)*Integer.read (place x t c r g) q13d7+
    (-18*x-9*c*x)*Integer.read (place x t c r g) q13d6+
    (6+18*c+24*t+18*t^2)*Integer.read (place x t c r g) q15d7+
    (3*x+12*c*x+18*t*x+9*t^2*x)*Integer.read (place x t c r g) q15d6+
    (-2-10*c-20*t+12*c*t+24*t^2+2*t^3)*Integer.read (place x t c r g) q17d7+
    (-x-6*c*x-14*t*x+4*c*t*x+9*t^2*x)*Integer.read (place x t c r g) q17d6=0 := by
  have v := exact_zero (place x t c r g) valid_h7 check_h7
  simp only [wh7,pairing,read_ph10d1,read_ph10d2,read_ph12d3,read_ph12d4,read_ph13d0,read_ph13d1,read_ph15d0,read_ph15d1,read_ph17d0,read_ph17d1,add_zero] at v
  linear_combination v

def wh8 : List (IP × IP) := [(ph10d2,q10d6),(ph12d4,q12d4),(ph13d1,q13d7),(ph15d1,q15d7),(ph17d1,q17d7)]

theorem valid_h8 : admissible wh8=true := by
  simp only [wh8,admissible,ok_ph10d2,ok_q10d6,ok_ph12d4,ok_q12d4,ok_ph13d1,ok_q13d7,ok_ph15d1,ok_q15d7,ok_ph17d1,ok_q17d7,Bool.true_and]

theorem check_h8 : collect 8 (blocks wh8)=[] := by decide +kernel

theorem identity_h8 (x t c r g : K) :
    (-x^2)*Integer.read (place x t c r g) q10d6+
    (-24*x^4)*Integer.read (place x t c r g) q12d4+
    (-18*x-9*c*x)*Integer.read (place x t c r g) q13d7+
    (3*x+12*c*x+18*t*x+9*t^2*x)*Integer.read (place x t c r g) q15d7+
    (-x-6*c*x-14*t*x+4*c*t*x+9*t^2*x)*Integer.read (place x t c r g) q17d7=0 := by
  have v := exact_zero (place x t c r g) valid_h8 check_h8
  simp only [wh8,pairing,read_ph10d2,read_ph12d4,read_ph13d1,read_ph15d1,read_ph17d1,add_zero] at v
  linear_combination v

#print axioms check_h3
#print axioms identity_h3
#print axioms check_h4
#print axioms identity_h4
#print axioms check_h5
#print axioms identity_h5
#print axioms check_h6
#print axioms identity_h6
#print axioms check_h7
#print axioms identity_h7
#print axioms check_h8
#print axioms identity_h8
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
