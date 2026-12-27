import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
noncomputable section
variable {K : Type} [Field K]

structure Relations (Y T V W : ℕ→K) (h : K) : Prop where
  y2 : Y 30=2*T 10+V 6
  y3 : Y 29=2*T 9+V 5
  y4 : Y 28=T 10^2+2*T 10*V 6+2*T 8+V 4
  y5 : Y 27=2*T 10*T 9+2*T 10*V 5+2*T 9*V 6+2*T 7+V 3
  y6 : Y 26=T 10^2*V 6+2*T 10*T 8+2*T 10*V 4+2*T 8*V 6+2*T 6+V 2
  y7 : Y 25=T 10^2*V 5+2*T 10*T 9*V 6+2*T 10*T 7+2*T 10*V 3+2*T 9*T 8+2*T 9*V 4+2*T 8*V 5+2*T 7*V 6+2*T 5+V 1
  y8 : Y 24=T 10^2*V 4+2*T 10*T 8*V 6+2*T 10*T 6+2*T 10*V 2+T 8^2+2*T 8*V 4+2*T 6*V 6+V 0
  y9 : Y 23=T 10^2*V 3+2*T 10*T 9*V 4+2*T 10*T 8*V 5+2*T 10*T 7*V 6+2*T 10*T 5+2*T 10*V 1+2*T 9*T 8*V 6+2*T 9*T 6
      +2*T 9*V 2+2*T 8*T 7+2*T 8*V 3+2*T 7*V 4+2*T 6*V 5+2*T 5*V 6+2*T 3
  y10 : Y 22=2*T 2+T 10^2*V 2+2*T 10*T 8*V 4+2*T 10*T 6*V 6+2*T 10*V 0+T 8^2*V 6+2*T 8*T 6+2*T 8*V 2+2*T 6*V 4
  y11 : Y 21=2*T 1+T 10^2*V 1+2*T 10*T 9*V 2+2*T 10*T 8*V 3+2*T 10*T 7*V 4+2*T 10*T 6*V 5+2*T 10*T 5*V 6+2*T 10*T 3
      +2*T 9*T 8*V 4+2*T 9*T 6*V 6+2*T 9*V 0+T 8^2*V 5+2*T 8*T 7*V 6+2*T 8*T 5+2*T 8*V 1+2*T 7*T 6
      +2*T 7*V 2+2*T 6*V 3+2*T 5*V 4+2*T 3*V 6
  y13 : Y 19=h+2*T 2*T 9+2*T 2*V 5+2*T 1*T 10+2*T 1*V 6+2*T 10*T 9*V 0+2*T 10*T 8*V 1+2*T 10*T 7*V 2+2*T 10*T 6*V 3
      +2*T 10*T 5*V 4+2*T 10*T 3*V 6+2*T 9*T 8*V 2+2*T 9*T 6*V 4+T 8^2*V 3+2*T 8*T 7*V 4+2*T 8*T 6*V 5
      +2*T 8*T 5*V 6+2*T 8*T 3+2*T 7*T 6*V 6+2*T 7*V 0+2*T 6*T 5+2*T 6*V 1+2*T 5*V 2+2*T 3*V 4
  l2 : T 10=V 6+W 2
  l3 : T 9=V 5+W 1
  l4 : T 8=V 6*W 2+V 4+W 0
  l5 : T 7=V 6*W 1+V 5*W 2+V 3
  l6 : T 6=V 6*W 0+V 4*W 2+V 2
  l7 : T 5=V 5*W 0+V 4*W 1+V 3*W 2+V 1

theorem Relations.leading {Y T V W : ℕ→K} {p : K} (h : Relations Y T V W p) :
    W 2=3*T 10-Y 30 ∧ W 1=3*T 9-Y 29 := by
  constructor
  · linear_combination h.y2-h.l2
  linear_combination h.y3-h.l3

#print axioms Relations.leading
#print axioms Relations
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Window
