import SecondPoleLinkPeakExtraPolynomial
import SecondPoleLinkPeakWindowTop

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
open Window
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

theorem read_convolution {K : Type} [Field K] (y t q o : ℕ→K)
    (step : ∀ k : ℕ,k≤32 → y k=(if k<12 then o k else 0)+convolution t q 12 20 k)
    (q20 : q 20=1) (q19 : q 19=0) (t12 : t 12=1) (t11 : t 11=0)
    (t4 : t 4=0) (t0 : t 0=0) :
    Relation y t q o := by
  constructor
  · have z := step 30 (by decide)
    change y 30=0+(0+t 10*q 20+0+t 12*q 18) at z
    rw [q20,t12] at z
    rw [z]
    ring
  · have z := step 29 (by decide)
    change y 29=0+(0+t 9*q 20+t 10*q 19+t 11*q 18+t 12*q 17) at z
    rw [q20,q19,t11,t12] at z
    rw [z]
    ring
  · have z := step 28 (by decide)
    change y 28=0+(0+t 8*q 20+0+t 10*q 18+0+t 12*q 16) at z
    rw [q20,t12] at z
    rw [z]
    ring
  · have z := step 27 (by decide)
    change y 27=0+(0+t 7*q 20+t 8*q 19+t 9*q 18+t 10*q 17+t 11*q 16+t 12*q 15) at z
    rw [q20,q19,t11,t12] at z
    rw [z]
    ring
  · have z := step 26 (by decide)
    change y 26=0+(0+t 6*q 20+0+t 8*q 18+0+t 10*q 16+0+t 12*q 14) at z
    rw [q20,t12] at z
    rw [z]
    ring
  · have z := step 25 (by decide)
    change y 25=0+(0+t 5*q 20+t 6*q 19+t 7*q 18+t 8*q 17+t 9*q 16+t 10*q 15+t 11*q 14+t 12*q 13) at z
    rw [q20,q19,t11,t12] at z
    rw [z]
    ring
  · have z := step 24 (by decide)
    change y 24=0+(0+t 4*q 20+0+t 6*q 18+0+t 8*q 16+0+t 10*q 14+0+t 12*q 12) at z
    rw [t4,q20,t12] at z
    rw [z]
    ring
  · have z := step 23 (by decide)
    change y 23=0+(0+t 3*q 20+t 4*q 19+t 5*q 18+t 6*q 17+t 7*q 16+t 8*q 15+t 9*q 14+t 10*q 13+t 11*q 12+t 12*q 11) at z
    rw [q20,t4,q19,t11,t12] at z
    rw [z]
    ring
  · have z := step 22 (by decide)
    change y 22=0+(0+t 2*q 20+0+t 4*q 18+0+t 6*q 16+0+t 8*q 14+0+t 10*q 12+0+t 12*q 10) at z
    rw [q20,t4,t12] at z
    rw [z]
    ring
  · have z := step 21 (by decide)
    change y 21=0+(0+t 1*q 20+t 2*q 19+t 3*q 18+t 4*q 17+t 5*q 16+t 6*q 15+t 7*q 14+t 8*q 13+t 9*q 12+t 10*q 11+t 11*q 10+t 12*q 9) at z
    rw [q20,q19,t4,t11,t12] at z
    rw [z]
    ring
  · have z := step 20 (by decide)
    change y 20=0+(0+t 0*q 20+0+t 2*q 18+0+t 4*q 16+0+t 6*q 14+0+t 8*q 12+0+t 10*q 10+0+t 12*q 8) at z
    rw [t0,q20,t4,t12] at z
    rw [z]
    ring
  · have z := step 19 (by decide)
    change y 19=0+(0+t 0*q 19+t 1*q 18+t 2*q 17+t 3*q 16+t 4*q 15+t 5*q 14+t 6*q 13+t 7*q 12+t 8*q 11+t 9*q 10+t 10*q 9+t 11*q 8+t 12*q 7) at z
    rw [t0,q19,t4,t11,t12] at z
    rw [z]
    ring
  · have z := step 18 (by decide)
    change y 18=0+(0+t 0*q 18+0+t 2*q 16+0+t 4*q 14+0+t 6*q 12+0+t 8*q 10+0+t 10*q 8+0+t 12*q 6) at z
    rw [t0,t4,t12] at z
    rw [z]
    ring
  · have z := step 17 (by decide)
    change y 17=0+(0+t 0*q 17+t 1*q 16+t 2*q 15+t 3*q 14+t 4*q 13+t 5*q 12+t 6*q 11+t 7*q 10+t 8*q 9+t 9*q 8+t 10*q 7+t 11*q 6+t 12*q 5) at z
    rw [t0,t4,t11,t12] at z
    rw [z]
    ring
  · have z := step 16 (by decide)
    change y 16=0+(0+t 0*q 16+0+t 2*q 14+0+t 4*q 12+0+t 6*q 10+0+t 8*q 8+0+t 10*q 6+0+t 12*q 4) at z
    rw [t0,t4,t12] at z
    rw [z]
    ring
  · have z := step 15 (by decide)
    change y 15=0+(0+t 0*q 15+t 1*q 14+t 2*q 13+t 3*q 12+t 4*q 11+t 5*q 10+t 6*q 9+t 7*q 8+t 8*q 7+t 9*q 6+t 10*q 5+t 11*q 4+t 12*q 3) at z
    rw [t0,t4,t11,t12] at z
    rw [z]
    ring
  · have z := step 14 (by decide)
    change y 14=0+(0+t 0*q 14+0+t 2*q 12+0+t 4*q 10+0+t 6*q 8+0+t 8*q 6+0+t 10*q 4+0+t 12*q 2) at z
    rw [t0,t4,t12] at z
    rw [z]
    ring
  · have z := step 13 (by decide)
    change y 13=0+(0+t 0*q 13+t 1*q 12+t 2*q 11+t 3*q 10+t 4*q 9+t 5*q 8+t 6*q 7+t 7*q 6+t 8*q 5+t 9*q 4+t 10*q 3+t 11*q 2+t 12*q 1) at z
    rw [t0,t4,t11,t12] at z
    rw [z]
    ring
  · have z := step 12 (by decide)
    change y 12=0+(0+t 0*q 12+0+t 2*q 10+0+t 4*q 8+0+t 6*q 6+0+t 8*q 4+0+t 10*q 2+0+t 12*q 0) at z
    rw [t0,t4,t12] at z
    rw [z]
    ring
  · have z := step 11 (by decide)
    change y 11=o 11+(0+t 0*q 11+t 1*q 10+t 2*q 9+t 3*q 8+t 4*q 7+t 5*q 6+t 6*q 5+t 7*q 4+t 8*q 3+t 9*q 2+t 10*q 1+t 11*q 0) at z
    rw [t0,t4,t11] at z
    rw [z]
    ring
  · have z := step 10 (by decide)
    change y 10=o 10+(0+t 0*q 10+0+t 2*q 8+0+t 4*q 6+0+t 6*q 4+0+t 8*q 2+0+t 10*q 0) at z
    rw [t0,t4] at z
    rw [z]
    ring
  · have z := step 9 (by decide)
    change y 9=o 9+(0+t 0*q 9+t 1*q 8+t 2*q 7+t 3*q 6+t 4*q 5+t 5*q 4+t 6*q 3+t 7*q 2+t 8*q 1+t 9*q 0) at z
    rw [t0,t4] at z
    rw [z]
    ring
  · have z := step 8 (by decide)
    change y 8=o 8+(0+t 0*q 8+0+t 2*q 6+0+t 4*q 4+0+t 6*q 2+0+t 8*q 0) at z
    rw [t0,t4] at z
    rw [z]
    ring
  · have z := step 7 (by decide)
    change y 7=o 7+(0+t 0*q 7+t 1*q 6+t 2*q 5+t 3*q 4+t 4*q 3+t 5*q 2+t 6*q 1+t 7*q 0) at z
    rw [t0,t4] at z
    rw [z]
    ring
  · have z := step 6 (by decide)
    change y 6=o 6+(0+t 0*q 6+0+t 2*q 4+0+t 4*q 2+0+t 6*q 0) at z
    rw [t0,t4] at z
    rw [z]
    ring
  · have z := step 5 (by decide)
    change y 5=o 5+(0+t 0*q 5+t 1*q 4+t 2*q 3+t 3*q 2+t 4*q 1+t 5*q 0) at z
    rw [t0,t4] at z
    rw [z]
    ring
  · have z := step 3 (by decide)
    change y 3=o 3+(0+t 0*q 3+t 1*q 2+t 2*q 1+t 3*q 0) at z
    rw [t0] at z
    rw [z]
    ring

#print axioms read_convolution
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
