import SecondPoleLinkPeakExtraFinalView1

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 23000
open Front
variable {K : Type} [Field K]

def raw3 (T V W P L O : ℕ→K) (t c s r : K) : K :=
  (- (O 8)*V 3+(O 3))
  +t*(- P 8*T 8*V 3+P 8*T 3+P 8*V 3*W 0+P 6*V 3*W 2+P 4*V 3- P 3*W 0- P 2*W 1- P 1*W 2)
  +t^2*(- L 2*W 1- L 1*W 2+L 6*V 3*W 2+L 4*V 3- L 3*W 0+P 11*W 0)+t^3*(V 3- 2*W 2*W 1)
  +c*(P 8*V 3- P 3)-2*c*t*(L 3)+s*(P 6*V 3- P 1+P 11*T 2)+s*t*(- 2*L 1+2*L 6*V 3+P 11*W 2)
  +2*c*s*(- V 6*V 3+V 1)+s^2*(- L 3+P 11+V 6*V 3*W 2- V 2*W 1- V 1*W 2)+r*(- P 2)+r*t*(- 2*L 2)
  +2*c*r*(V 2)+2*s*r*(V 0)-4*t*s*r+c*t*P 11-3*t^2*(W 1*s+W 2*r)

#print axioms raw3

def row6 (T V W P L O : ℕ→K) (t c s : K) : K :=
  termO6 V O+t*termT6 T V W P+t^2*termD6 V W L+t^3*termB6 V W+c*termC6 V P-2*c*t*termL6 L
  +s*termU6 V P+s*t*termS6 V L+2*c*s*termM6 V+s^2*termG6 V W L-3*t^2*s

#print axioms row6

def row5 (T V W P L O : ℕ→K) (t c s r : K) : K :=
  termO5 V O+t*termT5 T V W P+t^2*termD5 V W P L+t^3*termB5 V W+c*termC5 V P-2*c*t*termL5 L
  +s*termU5 V P+s*t*termS5 V P L+2*c*s*termM5 V+s^2*termG5 V W L+r*termV5 P+r*t*termR5 L
  +2*c*r*termN5 V+2*s*r*termZ5 V-3*t^2*r

#print axioms row5

def row3 (T V W P L O : ℕ→K) (t c s r : K) : K :=
  termO3 V W O+t*termT3 T V W P+t^2*termD3 V W P L+t^3*termB3 V W+c*termC3 V W P-2*c*t*termL3 V W L
  +s*termU3 T V W P+s*t*termS3 V W P L+2*c*s*termM3 V W+s^2*termG3 V W P L+r*termV3 V W P
  +r*t*termR3 V W L+2*c*r*termN3 V W+2*s*r*termZ3 V W-4*t*s*r+c*t*P 11
  -3*t^2*((W 1-(3*V 5+2*W 1)/8)*s+(W 2-(3*V 6+2*W 2)/8)*r)

#print axioms row3

theorem corrected_row [CharZero K] (T V W P L O : ℕ→K) (t c s r : K) :
    row3 T V W P L O t c s r=
      raw3 T V W P L O t c s r-
      (3*V 5+2*W 1)/8*row6 T V W P L O t c s-
      (3*V 6+2*W 2)/8*row5 T V W P L O t c s r := by
  unfold row3 raw3 row6 row5
  unfold termO3 termT3 termD3 termC3 termU3 termV3 termS3 termR3 termM3 termN3 termZ3 termB3 termL3 termG3
  unfold termO6 termT6 termD6 termC6 termU6 termS6 termM6 termB6 termL6 termG6
  unfold termO5 termT5 termD5 termC5 termU5 termV5 termS5 termR5 termM5 termN5 termZ5 termB5 termL5 termG5
  ring

#print axioms corrected_row

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Final
