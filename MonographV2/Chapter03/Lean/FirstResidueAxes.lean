import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Section 3.6, the two projective tests after the leading coordinate
has been separated. In the common r1 form the weights are 3,1,2,3,1,1
on a,d,t,c,s,w. The five successive charts are the original r1a, r1d,
r1t, r1c, r1s. In the s1 test the preceding row has already given a=0.
The displayed rows are the homogeneous representatives. -/
namespace MultiplicationBudget.BReflection.TenthAxes
variable {K : Type} [Field K] [CharP K 31]
set_option maxHeartbeats 3000000
set_option maxRecDepth 23000

theorem shared_axis (a d t c s w : K)
    (h0 : 2*s + 30*w=0)
    (h1 : 9*a*d + 10*a*s + 23*d^4 + 4*d^3*s + 29*d^2*t + 30*t^2 + 2*c*s=0)
    (h2 : 10*a + 4*d^3 + 22*d^2*w + 22*t*w + 2*c + 27*s^2*w=0)
    (h3 : 29*d^2 + 23*d*w + 29*t + 22*s*w=0)
    (h4 : 17*a*d^2 + 30*a*d*s + 30*a*t + 30*a*s^2 + 20*d^5 + 30*d^4*s + 18*d^3*t + 25*d^2*t*s + 29*d^2*c + 25*d*t^2 + 27*d*c*s + 28*t^2*s + 29*t*c=0)
    (h5 : 30*a*d + 9*a*s + 21*a*w + 30*d^4 + 19*d^3*w + 25*d^2*t + 8*d^2*s*w + 8*d*t*w + 27*d*c + 8*d*s^2*w + 28*t^2 + 8*t*s*w + 22*c*w=0)
    (h6 : 23*a + 15*d^3 + 6*d^2*s + 22*d^2*w + 25*d*t + 4*d*s*w + 27*t*s + 9*c + 13*s^2*w=0) :
    a=0 ∧ d=0 ∧ t=0 ∧ c=0 ∧ s=0 ∧ w=0 := by
  have h31 : (31 : K)=0 := by simpa using CharP.cast_eq_zero K 31
  have ew : w = 2*s := by
    linear_combination (-1)*h0 + (w)*h31
  rw [ew] at h2 h3 h5 h6
  have et : t = -d^2 - 8*d*s - 9*s^2 := by
    linear_combination (15)*h3 + (-14*d^2 - 22*d*s - 14*t - 21*s^2)*h31
  rw [et] at h1 h2 h4 h5 h6
  have ec : c = -5*a - 2*d^3 - 10*d*s^2 - 15*s^3 := by
    linear_combination (-15)*h2 + (5*a + 2*d^3 - 170*d*s^2 + c - 165*s^3)*h31
  rw [ec] at h1 h4 h5 h6
  have ea : a = 10*d^3 - d^2*s + 3*d*s^2 + 15*s^3 := by
    linear_combination (7)*h6 + (5*a + 6*d^3 + 40*d^2*s + 118*d*s^2 + 79*s^3)*h31
  rw [ea] at h1 h4 h5
  have b1 : -10*d^4 - 9*d^3*s - 6*d^2*s^2 + 2*d*s^3 + 13*s^4=0 := by
    linear_combination h1 + (-4*d^4 - 8*d^3*s - 72*d^2*s^2 - 143*d*s^3 - 77*s^4)*h31
  have b4 : -10*d^5 - 4*d^4*s - 8*d^3*s^2 + 9*d^2*s^3 + 6*d*s^4 - 7*s^5=0 := by
    linear_combination h4 + (3*d^5 - 286*d^4*s - 402*d^3*s^2 - 287*d^2*s^3 - 876*d*s^4 - 715*s^5)*h31
  have b5 : 14*d^4 - 8*d^3*s + 8*d^2*s^2 + 12*d*s^3 + 14*s^4=0 := by
    linear_combination h5 + (35*d^4 + 45*d^3*s - 49*d^2*s^2 - 27*d*s^3 + 35*s^4)*h31
  have hsp : s^6=0 := by
    linear_combination (-3*d^2 - d*s + s^2)*b1 + (-s)*b4 + (-11*d^2 - 3*d*s - 8*s^2)*b5 + (4*d^6 - 3*d^5*s + 5*d^4*s^2 + 3*d^3*s^3 + 10*d^2*s^4 + 5*d*s^5 + 3*s^6)*h31
  have hs : s=0 := eq_zero_of_pow_eq_zero hsp
  rw [hs] at b1
  have hdp : d^4=0 := by
    linear_combination 3*b1+d^4*h31
  have hd : d=0 := eq_zero_of_pow_eq_zero hdp
  simp only [hs,hd] at ea et ec ew
  subst w t c a
  simp [hs,hd]

theorem s_axis (d t c w r : K)
    (h0 : 11*d^2 + 11*t + 10*r=0)
    (h1 : 20*d^3 + 10*c=0)
    (h2 : 5*d^4 + 9*d^2*t + 20*t^2 + 24*w=0)
    (h3 : 14*d^2 + 14*t=0)
    (_h4 : 26*d^4 + d^2*t + 11*d*c + 16*t^2=0)
    (h5 : 19*d^3 + 11*d*t + 30*c=0) :
    d=0 ∧ t=0 ∧ c=0 ∧ w=0 ∧ r=0 := by
  have h31 : (31 : K)=0 := by simpa using CharP.cast_eq_zero K 31
  have et : t = -d^2 := by
    linear_combination (-11)*h3 + (5*d^2 + 5*t)*h31
  rw [et] at h5
  have ec : c = -2*d^3 := by
    linear_combination (-3)*h1 + (2*d^3 + c)*h31
  rw [ec] at h5
  have dp : d^3=0 := by
    linear_combination (-3)*h5 + (-5*d^3)*h31
  have hd : d=0 := eq_zero_of_pow_eq_zero dp
  have ht : t=0 := by rw [et,hd]; ring
  have hc : c=0 := by rw [ec,hd]; ring
  rw [hd,ht] at h0 h2
  refine ⟨hd,ht,hc,?_,?_⟩
  · linear_combination (-9)*h2 + (7*w)*h31
  · linear_combination (-3)*h0 + (r)*h31


#print axioms shared_axis
#print axioms s_axis
end MultiplicationBudget.BReflection.TenthAxes
