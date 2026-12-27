import SecondPoleLinkPeakExtraOcticLong2

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 7300000
set_option maxRecDepth 38000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}
variable {A B C Z : ℕ→K}
variable [chK : CharZero K]
include chK
structure Chain (V W Q A B C Z : ℕ→K) : Prop where
  eqA2 : A 10=Q 18- V 6
  eqA3 : A 9=Q 17- V 5
  eqA4 : A 8= -A 10*V 6+Q 16- V 4
  eqA5 : A 7= -A 10*V 5- A 9*V 6+Q 15- V 3
  eqA6 : A 6= -A 10*V 4- A 8*V 6+Q 14- V 2
  eqA7 : A 5= -A 10*V 3- A 9*V 4- A 8*V 5- A 7*V 6+Q 13- V 1
  eqA8 : A 4= -A 10*V 2- A 8*V 4- A 6*V 6+Q 12- V 0
  eqA9 : A 3= -A 10*V 1- A 9*V 2- A 8*V 3- A 7*V 4- A 6*V 5- A 5*V 6+Q 11
  eqA10 : A 2= -A 10*V 0- A 8*V 2- A 6*V 4- A 4*V 6+Q 10
  eqA11 : A 1= -A 9*V 0- A 8*V 1- A 7*V 2- A 6*V 3- A 5*V 4- A 4*V 5- A 3*V 6+Q 9
  eqA12 : A 0= -A 2*V 6- A 8*V 0- A 6*V 2- A 4*V 4+Q 8
  eqZ17 : Z 0= -A 2*V 1- A 1*V 2- A 0*V 3- A 3*V 0+Q 3
  eqB2 : B 6=A 10- W 2
  eqB3 : B 5=A 9- W 1
  eqB4 : B 4=A 10*V 6- A 10*W 2+A 8- B 6*V 6- V 4
  eqB5 : B 3=A 10*V 5- A 10*W 1+A 9*V 6- A 9*W 2+A 7- B 6*V 5- B 5*V 6- V 3
  eqB6 : B 2=A 8*V 6- A 8*W 2+A 6- B 6*V 4- B 4*V 6- V 2
  eqB7 : B 1=A 8*V 5- A 8*W 1+A 7*V 6- A 7*W 2+A 5- B 6*V 3- B 5*V 4- B 4*V 5- B 3*V 6- V 1
  eqB8 : B 0=A 6*V 6- A 6*W 2+A 4- B 6*V 2- B 4*V 4- B 2*V 6- V 0
  eqZ13 : Z 1=A 2*V 5- A 2*W 1+A 1*V 6- A 1*W 2- B 3*V 0- B 2*V 1- B 1*V 2- B 0*V 3
  eqC2 : C 2=B 6- W 2
  eqC3 : C 1=B 5- W 1
  eqC4 : C 0=B 6*V 6- B 6*W 2+B 4- C 2*V 6- V 4
  eqZ9 : Z 2=B 2*V 5- B 2*W 1+B 1*V 6- B 1*W 2- C 2*V 1- C 1*V 2- C 0*V 3

#print axioms Chain

theorem Chain.a2 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 2 (A 10) (3/8*x.y 30*x.z+x.a)
      (0) := by
  have w1 := (lowerq2 l h).sub (h.v2)
  apply (w1).adjust
  · linear_combination s.eqA2
  · ring
  ring

#print axioms Chain.a2

theorem Chain.a3 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 3 (A 9) (3/8*x.y 29+x.b)
      (0) := by
  have w1 := (lowerq3 l h).sub (h.v3)
  apply (w1).adjust
  · linear_combination s.eqA3
  · ring
  ring

#print axioms Chain.a3

theorem Chain.a4 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 4 (A 8) ((μ*x.d))
      (0) := by
  have w1 := (lowerq4 l h).sub ((s.a2 l h).cross (h.v2) h.scale (by decide) (by decide))
  have w2 := (w1).sub (h.v4)
  apply (w2).adjust
  · linear_combination s.eqA4
  · ring
  ring

#print axioms Chain.a4

theorem Chain.a5 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 5 (A 7) (- 19/96*x.y 30*x.y 29*x.z+1/4*x.y 30*x.b*x.z+1/4*x.y 29*x.a+1/3*x.y 27*x.z- 2*x.a*x.b)
      (0) := by
  have w1 := (lowerq5 l h).sub ((s.a2 l h).mul (h.v3) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((s.a3 l h).mul (h.v2) h.scale (by decide) (by decide))
  have w3 := (w2).sub (h.v5)
  apply (w3).adjust
  · linear_combination s.eqA5
  · ring
  ring

#print axioms Chain.a5

theorem Chain.a6 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 6 (A 6) (1/4*x.y 30*(μ*x.d)*x.z- 2*x.a*(μ*x.d)+1/3*(μ*x.f))
      (125/1536*x.y 30^3*x.z^3- 25/64*x.y 30^2*x.a*x.z^2- 7/24*x.y 30*x.y 28*x.z+5/8*x.y 30*x.a^2*x.z
     +x.y 28*x.a+1/3*x.y 26*x.z- 1/3*x.a^3) := by
  have w1 := (lowerq6 l h).sub ((s.a2 l h).mul (h.v4) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((s.a4 l h).mul (h.v2) h.scale (by decide) (by decide))
  have w3 := (w2).sub (h.v6)
  apply (w3).adjust
  · linear_combination s.eqA6
  · ring
  ring

#print axioms Chain.a6

theorem Chain.a7 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 7 (A 5) (1/4*x.y 29*(μ*x.d)- 2*x.b*(μ*x.d)+1/3*(μ*x.g))
      (299/1536*x.y 30^2*x.y 29*x.z^2- 21/64*x.y 30^2*x.b*x.z^2- 31/96*x.y 30*x.y 29*x.a*x.z
     - 5/24*x.y 30*x.y 27*x.z^2+1/4*x.y 30*x.a*x.b*x.z- 7/24*x.y 29*x.y 28+1/8*x.y 29*x.a^2+x.y 28*x.b
     +1/3*x.y 27*x.a*x.z+1/3*x.y 25+3*x.a^2*x.b) := by
  have w1 := (lowerq7 l h).sub ((s.a2 l h).cross (h.v5) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((s.a3 l h).mul (h.v4) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((s.a4 l h).mul (h.v3) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((s.a5 l h).cross (h.v2) h.scale (by decide) (by decide))
  have w5 := (w4).sub (h.v7)
  apply (w5).adjust
  · linear_combination s.eqA7
  · ring
  ring

#print axioms Chain.a7

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 7300000
set_option maxRecDepth 38000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}
variable {A B C Z : ℕ→K}
variable [chK : CharZero K]
include chK

theorem Chain.a8 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 8 (A 4) (0)
      (0) := by
  have w1 := (lowerq8 l h).sub ((s.a2 l h).cross (h.v6) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((s.a4 l h).mul (h.v4) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((s.a6 l h).cross (h.v2) h.scale (by decide) (by decide))
  have w4 := (w3).sub (h.v8)
  apply (w4).adjust
  · linear_combination s.eqA8
  · ring
  ring

#print axioms Chain.a8

theorem Chain.a9 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 9 (A 3) (1/32*x.y 30*x.y 29*(μ*x.d)*x.z- 1/4*x.y 30*x.b*(μ*x.d)*x.z+1/24*x.y 30*(μ*x.g)*x.z
     - 1/4*x.y 29*x.a*(μ*x.d)+1/24*x.y 29*(μ*x.f)- 30*x.a*x.b*(μ*x.d)+x.a*(μ*x.g)+x.b*(μ*x.f)
     +1/2*(μ*x.e))
      (- 1507/6144*x.y 30^3*x.y 29*x.z^3- 11/256*x.y 30^3*x.b*x.z^3- 67/768*x.y 30^2*x.y 29*x.a*x.z^2
     +107/384*x.y 30^2*x.y 27*x.z^3- 107/32*x.y 30^2*x.a*x.b*x.z^2+35/64*x.y 30*x.y 29*x.y 28*x.z
     - 11/32*x.y 30*x.y 29*x.a^2*x.z+1/8*x.y 30*x.y 28*x.b*x.z+1/24*x.y 30*x.y 27*x.a*x.z^2
     - 1/3*x.y 30*x.y 25*x.z+39/4*x.y 30*x.a^2*x.b*x.z+1/8*x.y 29*x.y 28*x.a- 1/3*x.y 29*x.y 26*x.z
     +7/12*x.y 29*x.a^3- 1/3*x.y 28*x.y 27*x.z+11*x.y 28*x.a*x.b+1/2*x.y 27*x.a^2*x.z+1/2*x.y 23*x.z
     +30*x.a^3*x.b) := by
  have w1 := (lowerq9 l h).sub ((s.a2 l h).mul (h.v7) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((s.a3 l h).mul (h.v6) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((s.a4 l h).mul (h.v5) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((s.a5 l h).mul (h.v4) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((s.a6 l h).mul (h.v3) h.scale (by decide) (by decide))
  have w6 := (w5).sub ((s.a7 l h).mul (h.v2) h.scale (by decide) (by decide))
  apply (w6).adjust
  · linear_combination s.eqA9
  · ring
  ring

#print axioms Chain.a9

theorem Chain.a10 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 10 (A 2) (- 12*x.a*(μ*x.d)^2+(μ*x.d)*(μ*x.f))
      (- 1/512*x.y 30^3*(μ*x.d)*x.z^3- 153/64*x.y 30^2*x.a*(μ*x.d)*x.z^2+3/32*x.y 30^2*(μ*x.f)*x.z^2
     +69/8*x.y 30*x.a^2*(μ*x.d)*x.z- 1/2*x.y 30*x.a*(μ*x.f)*x.z+8*x.y 28*x.a*(μ*x.d)
     - 1/3*x.y 28*(μ*x.f)+21*x.a^3*(μ*x.d)- 2*x.a^2*(μ*x.f)) := by
  have w1 := (lowerq10 l h).sub ((s.a2 l h).mul (h.v8) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((s.a4 l h).mul (h.v6) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((s.a6 l h).mul (h.v4) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((s.a8 l h).mul (h.v2) h.scale (by decide) (by decide))
  apply (w4).adjust
  · linear_combination s.eqA10
  · ring
  ring

#print axioms Chain.a10

theorem Chain.a11 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 11 (A 1) (- 12*x.b*(μ*x.d)^2+(μ*x.d)*(μ*x.g))
      (- 1/512*x.y 30^2*x.y 29*(μ*x.d)*x.z^2- 155/64*x.y 30^2*x.b*(μ*x.d)*x.z^2+19/192*x.y 30^2*(μ*x.g)*x.z^2
     +1/32*x.y 30*x.y 29*x.a*(μ*x.d)*x.z- 1/192*x.y 30*x.y 29*(μ*x.f)*x.z
     +27/4*x.y 30*x.a*x.b*(μ*x.d)*x.z- 1/4*x.y 30*x.a*(μ*x.g)*x.z- 1/8*x.y 30*x.b*(μ*x.f)*x.z
     +15/8*x.y 29*x.a^2*(μ*x.d)- 1/8*x.y 29*x.a*(μ*x.f)+8*x.y 28*x.b*(μ*x.d)- 1/3*x.y 28*(μ*x.g)
     +21*x.a^2*x.b*(μ*x.d)+x.a^2*(μ*x.g)- 3*x.a*x.b*(μ*x.f)) := by
  have w1 := (lowerq11 l h).sub ((s.a3 l h).mul (h.v8) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((s.a4 l h).mul (h.v7) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((s.a5 l h).cross (h.v6) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((s.a6 l h).cross (h.v5) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((s.a7 l h).mul (h.v4) h.scale (by decide) (by decide))
  have w6 := (w5).sub ((s.a8 l h).mul (h.v3) h.scale (by decide) (by decide))
  have w7 := (w6).sub ((s.a9 l h).cross (h.v2) h.scale (by decide) (by decide))
  apply (w7).adjust
  · linear_combination s.eqA11
  · ring
  ring

#print axioms Chain.a11

theorem Chain.a12 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 12 (A 0) (- 4*(μ*x.d)^3)
      (- 27/32*x.y 30^2*(μ*x.d)^2*x.z^2+9/2*x.y 30*x.a*(μ*x.d)^2*x.z- 1/4*x.y 30*(μ*x.d)*(μ*x.f)*x.z
     +3*x.y 28*(μ*x.d)^2+18*x.a^2*(μ*x.d)^2- 6*x.a*(μ*x.d)*(μ*x.f)+1/3*(μ*x.f)^2) := by
  have w1 := (lowerq12 l h).sub ((s.a10 l h).cross (h.v2) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((s.a4 l h).mul (h.v8) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((s.a6 l h).cross (h.v6) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((s.a8 l h).mul (h.v4) h.scale (by decide) (by decide))
  apply (w4).adjust
  · linear_combination s.eqA12
  · ring
  ring

#print axioms Chain.a12

theorem Chain.z17 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 17 (Z 0) (- 35/24*x.y 30*x.y 29*(μ*x.d)^3*x.z- 5*x.y 30*x.b*(μ*x.d)^3*x.z+1/4*x.y 30*(μ*x.d)^2*(μ*x.g)*x.z
     - 5*x.y 29*x.a*(μ*x.d)^3+1/4*x.y 29*(μ*x.d)^2*(μ*x.f)+5/3*x.y 27*(μ*x.d)^3*x.z
     +600*x.a*x.b*(μ*x.d)^3- 34*x.a*(μ*x.d)^2*(μ*x.g)- 34*x.b*(μ*x.d)^2*(μ*x.f)
     +2*(μ*x.d)*(μ*x.f)*(μ*x.g))
      (175/256*x.y 30^3*x.y 29*(μ*x.d)^2*x.z^3+45/64*x.y 30^3*x.b*(μ*x.d)^2*x.z^3
     - 77/768*x.y 30^3*(μ*x.d)*(μ*x.g)*x.z^3+409/64*x.y 30^2*x.y 29*x.a*(μ*x.d)^2*x.z^2
     - 119/256*x.y 30^2*x.y 29*(μ*x.d)*(μ*x.f)*x.z^2- 49/64*x.y 30^2*x.y 27*(μ*x.d)^2*x.z^3
     +795/4*x.y 30^2*x.a*x.b*(μ*x.d)^2*x.z^2- 239/32*x.y 30^2*x.a*(μ*x.d)*(μ*x.g)*x.z^2
     - 237/32*x.y 30^2*x.b*(μ*x.d)*(μ*x.f)*x.z^2+3/16*x.y 30^2*(μ*x.f)*(μ*x.g)*x.z^2
     - 35/32*x.y 30*x.y 29*x.y 28*(μ*x.d)^2*x.z+55/2*x.y 30*x.y 29*x.a^2*(μ*x.d)^2*x.z
     - 143/48*x.y 30*x.y 29*x.a*(μ*x.d)*(μ*x.f)*x.z+11/144*x.y 30*x.y 29*(μ*x.f)^2*x.z
     - 9/4*x.y 30*x.y 28*x.b*(μ*x.d)^2*x.z+1/3*x.y 30*x.y 28*(μ*x.d)*(μ*x.g)*x.z
     - 35/4*x.y 30*x.y 27*x.a*(μ*x.d)^2*x.z^2+7/12*x.y 30*x.y 27*(μ*x.d)*(μ*x.f)*x.z^2
     +11/8*x.y 30*x.y 25*(μ*x.d)^2*x.z- 555*x.y 30*x.a^2*x.b*(μ*x.d)^2*x.z
     +91/4*x.y 30*x.a^2*(μ*x.d)*(μ*x.g)*x.z+57/2*x.y 30*x.a*x.b*(μ*x.d)*(μ*x.f)*x.z
     - x.y 30*x.a*(μ*x.f)*(μ*x.g)*x.z- 1/6*x.y 30*x.b*(μ*x.f)^2*x.z- 9/4*x.y 29*x.y 28*x.a*(μ*x.d)^2
     +1/3*x.y 29*x.y 28*(μ*x.d)*(μ*x.f)+11/8*x.y 29*x.y 26*(μ*x.d)^2*x.z- 35*x.y 29*x.a^3*(μ*x.d)^2
     +17/4*x.y 29*x.a^2*(μ*x.d)*(μ*x.f)- 1/6*x.y 29*x.a*(μ*x.f)^2- 630*x.y 28*x.a*x.b*(μ*x.d)^2
     +24*x.y 28*x.a*(μ*x.d)*(μ*x.g)+24*x.y 28*x.b*(μ*x.d)*(μ*x.f)- 2/3*x.y 28*(μ*x.f)*(μ*x.g)
     - 25*x.y 27*x.a^2*(μ*x.d)^2*x.z+10/3*x.y 27*x.a*(μ*x.d)*(μ*x.f)*x.z- 1/9*x.y 27*(μ*x.f)^2*x.z
     +9*x.y 26*x.b*(μ*x.d)^2*x.z- 2/3*x.y 26*(μ*x.d)*(μ*x.g)*x.z+9*x.y 25*x.a*(μ*x.d)^2
     - 2/3*x.y 25*(μ*x.d)*(μ*x.f)- 2*x.y 23*(μ*x.d)^2*x.z- 2880*x.a^3*x.b*(μ*x.d)^2
     +146/3*x.a^3*(μ*x.d)*(μ*x.g)+342*x.a^2*x.b*(μ*x.d)*(μ*x.f)- 4*x.a^2*(μ*x.f)*(μ*x.g)
     - 28/3*x.a*x.b*(μ*x.f)^2) := by
  have w1 := (lowerq17 l h).sub ((s.a10 l h).mul (h.v7) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((s.a11 l h).mul (h.v6) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((s.a12 l h).mul (h.v5) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((s.a9 l h).mul (h.v8) h.scale (by decide) (by decide))
  apply (w4).adjust
  · linear_combination s.eqZ17
  · ring
  ring

#print axioms Chain.z17

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 7300000
set_option maxRecDepth 38000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}
variable {A B C Z : ℕ→K}
variable [chK : CharZero K]
include chK

theorem Chain.b2 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 2 (B 6) (1/4*x.y 30*x.z- 2*x.a)
      (0) := by
  have w1 := (s.a2 l h).sub (h.w2)
  apply (w1).adjust
  · linear_combination s.eqB2
  · ring
  ring

#print axioms Chain.b2

theorem Chain.b3 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 3 (B 5) (1/4*x.y 29- 2*x.b)
      (0) := by
  have w1 := (s.a3 l h).sub (h.w3)
  apply (w1).adjust
  · linear_combination s.eqB3
  · ring
  ring

#print axioms Chain.b3

theorem Chain.b4 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 4 (B 4) (3*(μ*x.d))
      (5/16*x.y 30^2*x.z^2- x.y 30*x.a*x.z- x.y 28- 12*x.a^2) := by
  have w1 := ((s.a2 l h).cross (h.v2) h.scale (by decide) (by decide)).add (s.a4 l h)
  have w2 := (w1).sub ((s.a2 l h).cross (h.w2) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((s.b2 l h).cross (h.v2) h.scale (by decide) (by decide))
  have w4 := (w3).sub (h.v4)
  apply (w4).adjust
  · linear_combination s.eqB4
  · ring
  ring

#print axioms Chain.b4

theorem Chain.b5 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 5 (B 3) (1/32*x.y 30*x.y 29*x.z- 1/4*x.y 30*x.b*x.z- 1/4*x.y 29*x.a- 30*x.a*x.b)
      (0) := by
  have w1 := ((s.a2 l h).mul (h.v3) h.scale (by decide) (by decide)).add ((s.a3 l h).mul (h.v2) h.scale (by decide) (by decide))
  have w2 := (w1).add (s.a5 l h)
  have w3 := (w2).sub ((s.a2 l h).mul (h.w3) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((s.a3 l h).mul (h.w2) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((s.b2 l h).mul (h.v3) h.scale (by decide) (by decide))
  have w6 := (w5).sub ((s.b3 l h).mul (h.v2) h.scale (by decide) (by decide))
  have w7 := (w6).sub (h.v5)
  apply (w7).adjust
  · linear_combination s.eqB5
  · ring
  ring

#print axioms Chain.b5

theorem Chain.b6 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 6 (B 2) (3/8*x.y 30*(μ*x.d)*x.z- 15*x.a*(μ*x.d)+(μ*x.f))
      (19/512*x.y 30^3*x.z^3- 101/64*x.y 30^2*x.a*x.z^2- 1/8*x.y 30*x.y 28*x.z+33/8*x.y 30*x.a^2*x.z
     +5*x.y 28*x.a- 15*x.a^3) := by
  have w1 := ((s.a4 l h).mul (h.v2) h.scale (by decide) (by decide)).add (s.a6 l h)
  have w2 := (w1).sub ((s.a4 l h).mul (h.w2) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((s.b2 l h).mul (h.v4) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((s.b4 l h).mul (h.v2) h.scale (by decide) (by decide))
  have w5 := (w4).sub (h.v6)
  apply (w5).adjust
  · linear_combination s.eqB6
  · ring
  ring

#print axioms Chain.b6

theorem Chain.b7 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 7 (B 1) (3/8*x.y 29*(μ*x.d)- 15*x.b*(μ*x.d)+(μ*x.g))
      (19/512*x.y 30^2*x.y 29*x.z^2- 95/64*x.y 30^2*x.b*x.z^2- 3/32*x.y 30*x.y 29*x.a*x.z
     +15/4*x.y 30*x.a*x.b*x.z- 1/8*x.y 29*x.y 28+3/8*x.y 29*x.a^2+5*x.y 28*x.b- 15*x.a^2*x.b) := by
  have w1 := ((s.a4 l h).mul (h.v3) h.scale (by decide) (by decide)).add ((s.a5 l h).cross (h.v2) h.scale (by decide) (by decide))
  have w2 := (w1).add (s.a7 l h)
  have w3 := (w2).sub ((s.a4 l h).mul (h.w3) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((s.a5 l h).cross (h.w2) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((s.b2 l h).cross (h.v5) h.scale (by decide) (by decide))
  have w6 := (w5).sub ((s.b3 l h).mul (h.v4) h.scale (by decide) (by decide))
  have w7 := (w6).sub ((s.b4 l h).mul (h.v3) h.scale (by decide) (by decide))
  have w8 := (w7).sub ((s.b5 l h).cross (h.v2) h.scale (by decide) (by decide))
  have w9 := (w8).sub (h.v7)
  apply (w9).adjust
  · linear_combination s.eqB7
  · ring
  ring

#print axioms Chain.b7

theorem Chain.b8 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 8 (B 0) (3*(μ*x.d)^2)
      (63/64*x.y 30^2*(μ*x.d)*x.z^2- 3/4*x.y 30*x.a*(μ*x.d)*x.z- 1/8*x.y 30*(μ*x.f)*x.z- 3*x.y 28*(μ*x.d)
     - 9*x.a^2*(μ*x.d)- 3*x.a*(μ*x.f)) := by
  have w1 := ((s.a6 l h).cross (h.v2) h.scale (by decide) (by decide)).add (s.a8 l h)
  have w2 := (w1).sub ((s.a6 l h).cross (h.w2) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((s.b2 l h).cross (h.v6) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((s.b4 l h).mul (h.v4) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((s.b6 l h).cross (h.v2) h.scale (by decide) (by decide))
  have w6 := (w5).sub (h.v8)
  apply (w6).adjust
  · linear_combination s.eqB8
  · ring
  ring

#print axioms Chain.b8

theorem Chain.z13 (s : Chain V W Q A B C Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 13 (Z 1) (7/8*x.y 30*x.y 29*(μ*x.d)^2*x.z- 15/2*x.y 30*x.b*(μ*x.d)^2*x.z+5/8*x.y 30*(μ*x.d)*(μ*x.g)*x.z
     - 15/2*x.y 29*x.a*(μ*x.d)^2+5/8*x.y 29*(μ*x.d)*(μ*x.f)- x.y 27*(μ*x.d)^2*x.z
     +480*x.a*x.b*(μ*x.d)^2- 25*x.a*(μ*x.d)*(μ*x.g)- 25*x.b*(μ*x.d)*(μ*x.f)+4/3*(μ*x.f)*(μ*x.g))
      (21/128*x.y 30^3*x.y 29*(μ*x.d)*x.z^3- 25/64*x.y 30^3*x.b*(μ*x.d)*x.z^3- 17/1536*x.y 30^3*(μ*x.g)*x.z^3
     +87/64*x.y 30^2*x.y 29*x.a*(μ*x.d)*x.z^2- 99/512*x.y 30^2*x.y 29*(μ*x.f)*x.z^2
     - 15/64*x.y 30^2*x.y 27*(μ*x.d)*x.z^3+105*x.y 30^2*x.a*x.b*(μ*x.d)*x.z^2
     - 187/64*x.y 30^2*x.a*(μ*x.g)*x.z^2- 177/64*x.y 30^2*x.b*(μ*x.f)*x.z^2
     - 21/32*x.y 30*x.y 29*x.y 28*(μ*x.d)*x.z+47/4*x.y 30*x.y 29*x.a^2*(μ*x.d)*x.z
     - 155/96*x.y 30*x.y 29*x.a*(μ*x.f)*x.z+5/4*x.y 30*x.y 28*x.b*(μ*x.d)*x.z
     +1/24*x.y 30*x.y 28*(μ*x.g)*x.z- 13/4*x.y 30*x.y 27*x.a*(μ*x.d)*x.z^2
     +7/24*x.y 30*x.y 27*(μ*x.f)*x.z^2- 1/8*x.y 30*x.y 25*(μ*x.d)*x.z
     - 285*x.y 30*x.a^2*x.b*(μ*x.d)*x.z+55/8*x.y 30*x.a^2*(μ*x.g)*x.z+45/4*x.y 30*x.a*x.b*(μ*x.f)*x.z
     +5/4*x.y 29*x.y 28*x.a*(μ*x.d)+1/24*x.y 29*x.y 28*(μ*x.f)- 1/8*x.y 29*x.y 26*(μ*x.d)*x.z
     - 25*x.y 29*x.a^3*(μ*x.d)+5/8*x.y 29*x.a^2*(μ*x.f)+x.y 28*x.y 27*(μ*x.d)*x.z
     - 330*x.y 28*x.a*x.b*(μ*x.d)+9*x.y 28*x.a*(μ*x.g)+9*x.y 28*x.b*(μ*x.f)
     - 7*x.y 27*x.a^2*(μ*x.d)*x.z+5/3*x.y 27*x.a*(μ*x.f)*x.z+5*x.y 26*x.b*(μ*x.d)*x.z
     - 1/3*x.y 26*(μ*x.g)*x.z+5*x.y 25*x.a*(μ*x.d)- 1/3*x.y 25*(μ*x.f)- 1040*x.a^3*x.b*(μ*x.d)
     - 35/3*x.a^3*(μ*x.g)+135*x.a^2*x.b*(μ*x.f)) := by
  have w1 := ((s.a10 l h).mul (h.v3) h.scale (by decide) (by decide)).add ((s.a11 l h).mul (h.v2) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((s.a10 l h).mul (h.w3) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((s.a11 l h).mul (h.w2) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((s.b5 l h).mul (h.v8) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((s.b6 l h).mul (h.v7) h.scale (by decide) (by decide))
  have w6 := (w5).sub ((s.b7 l h).mul (h.v6) h.scale (by decide) (by decide))
  have w7 := (w6).sub ((s.b8 l h).mul (h.v5) h.scale (by decide) (by decide))
  apply (w7).adjust
  · linear_combination s.eqZ13
  · ring
  ring

#print axioms Chain.z13

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
