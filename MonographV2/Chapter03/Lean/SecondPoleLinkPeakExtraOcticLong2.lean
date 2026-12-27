import SecondPoleLinkPeakExtraOcticBox

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 7300000
set_option maxRecDepth 38000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}
variable [chK : CharZero K]
include chK
theorem lowerq2 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 2 (Q 18)
      (5/8*x.y 30*x.z- x.a)
      (0) := by
  have yy : Mark v μ δ I J 2 (Y 30) (x.y 30*x.z) (0) := h.tag 30
  have w0 := (yy).sub (h.t2)
  apply (w0).adjust
  · linear_combination -l.eq2
  · ring
  ring

#print axioms lowerq2

theorem lowerq3 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 3 (Q 17)
      (5/8*x.y 29- x.b)
      (0) := by
  have yy : Mark v μ δ I J 3 (Y 29) (x.y 29) (0) := h.tag 29
  have w0 := (yy).sub (h.t3)
  apply (w0).adjust
  · linear_combination -l.eq3
  · ring
  ring

#print axioms lowerq3

theorem lowerq4 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 4 (Q 16)
      (- (μ*x.d))
      (- 15/64*x.y 30^2*x.z^2- 1/4*x.y 30*x.a*x.z+x.y 28+x.a^2) := by
  have yy : Mark v μ δ I J 4 (Y 28) (0) (x.y 28) := h.tag 28
  have w0 := (yy).sub ((lowerq2 l h).cross (h.t2) h.scale (by decide) (by decide))
  have w1 := (w0).sub (h.t4)
  apply (w1).adjust
  · linear_combination -l.eq4
  · ring
  ring

#print axioms lowerq4

theorem lowerq5 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 5 (Q 15)
      (- 13/48*x.y 30*x.y 29*x.z- 1/2*x.y 30*x.b*x.z- 1/2*x.y 29*x.a+2/3*x.y 27*x.z+4*x.a*x.b)
      (0) := by
  have yy : Mark v μ δ I J 5 (Y 27) (x.y 27*x.z) (0) := h.tag 27
  have w0 := (yy).sub ((lowerq2 l h).mul (h.t3) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq3 l h).mul (h.t2) h.scale (by decide) (by decide))
  have w2 := (w1).sub (h.t5)
  apply (w2).adjust
  · linear_combination -l.eq5
  · ring
  ring

#print axioms lowerq5

theorem lowerq6 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 6 (Q 14)
      (- 1/2*x.y 30*(μ*x.d)*x.z+4*x.a*(μ*x.d)- 1/3*(μ*x.f))
      (5/768*x.y 30^3*x.z^3+23/32*x.y 30^2*x.a*x.z^2- 1/12*x.y 30*x.y 28*x.z- 3/4*x.y 30*x.a^2*x.z
     - 2*x.y 28*x.a+2/3*x.y 26*x.z- 2/3*x.a^3) := by
  have yy : Mark v μ δ I J 6 (Y 26) (0) (x.y 26*x.z) := h.tag 26
  have w0 := (yy).sub ((lowerq2 l h).mul (h.t4) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq4 l h).mul (h.t2) h.scale (by decide) (by decide))
  have w2 := (w1).sub (h.t6)
  apply (w2).adjust
  · linear_combination -l.eq6
  · ring
  ring

#print axioms lowerq6

theorem lowerq7 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 7 (Q 13)
      (- 1/2*x.y 29*(μ*x.d)+4*x.b*(μ*x.d)- 1/3*(μ*x.g))
      (91/768*x.y 30^2*x.y 29*x.z^2+19/32*x.y 30^2*x.b*x.z^2+25/48*x.y 30*x.y 29*x.a*x.z
     - 1/4*x.y 30*x.y 27*x.z^2+1/2*x.y 30*x.a*x.b*x.z- 1/12*x.y 29*x.y 28+1/4*x.y 29*x.a^2
     - 2*x.y 28*x.b- 2/3*x.y 27*x.a*x.z+2/3*x.y 25- 10*x.a^2*x.b) := by
  have yy : Mark v μ δ I J 7 (Y 25) (0) (x.y 25) := h.tag 25
  have w0 := (yy).sub ((lowerq2 l h).cross (h.t5) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq3 l h).mul (h.t4) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq4 l h).mul (h.t3) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((lowerq5 l h).cross (h.t2) h.scale (by decide) (by decide))
  have w4 := (w3).sub (h.t7)
  apply (w4).adjust
  · linear_combination -l.eq7
  · ring
  ring

#print axioms lowerq7

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 7300000
set_option maxRecDepth 38000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}
variable [chK : CharZero K]
include chK
theorem lowerq8 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 8 (Q 12)
      ((μ*x.d)^2)
      (17/64*x.y 30^2*(μ*x.d)*x.z^2+3/4*x.y 30*x.a*(μ*x.d)*x.z- 1/12*x.y 30*(μ*x.f)*x.z- x.y 28*(μ*x.d)
     - 7*x.a^2*(μ*x.d)+2/3*x.a*(μ*x.f)) := by
  have yy : Mark v μ δ I J 8 (Y 24) (0) (0) := h.tag 24
  have w0 := (yy).sub ((lowerq2 l h).cross (h.t6) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq4 l h).mul (h.t4) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq6 l h).cross (h.t2) h.scale (by decide) (by decide))
  apply (w2).adjust
  · linear_combination -l.eq8
  · ring
  ring

#print axioms lowerq8

theorem lowerq9 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 9 (Q 11)
      (5/48*x.y 30*x.y 29*(μ*x.d)*x.z+3/2*x.y 30*x.b*(μ*x.d)*x.z- 1/8*x.y 30*(μ*x.g)*x.z
     +3/2*x.y 29*x.a*(μ*x.d)- 1/8*x.y 29*(μ*x.f)- 1/3*x.y 27*(μ*x.d)*x.z+12*x.a*x.b*(μ*x.d)
     - 1/3*x.a*(μ*x.g)- 1/3*x.b*(μ*x.f)+1/2*(μ*x.e))
      (- 21/1024*x.y 30^3*x.y 29*x.z^3+61/384*x.y 30^3*x.b*x.z^3+59/384*x.y 30^2*x.y 29*x.a*x.z^2
     +3/128*x.y 30^2*x.y 27*x.z^3+9/16*x.y 30^2*x.a*x.b*x.z^2+5/64*x.y 30*x.y 29*x.y 28*x.z
     - 25/48*x.y 30*x.y 29*x.a^2*x.z- 11/24*x.y 30*x.y 28*x.b*x.z+1/8*x.y 30*x.y 27*x.a*x.z^2
     - 1/8*x.y 30*x.y 25*x.z- 15/2*x.y 30*x.a^2*x.b*x.z- 11/24*x.y 29*x.y 28*x.a
     - 1/8*x.y 29*x.y 26*x.z- 1/2*x.y 29*x.a^3- 3*x.y 28*x.a*x.b+1/6*x.y 27*x.a^2*x.z
     - 1/3*x.y 26*x.b*x.z- 1/3*x.y 25*x.a+1/2*x.y 23*x.z- 44/3*x.a^3*x.b) := by
  have yy : Mark v μ δ I J 9 (Y 23) (0) (x.y 23*x.z) := h.tag 23
  have w0 := (yy).sub ((lowerq2 l h).mul (h.t7) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq3 l h).mul (h.t6) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq4 l h).mul (h.t5) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((lowerq5 l h).mul (h.t4) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((lowerq6 l h).mul (h.t3) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((lowerq7 l h).mul (h.t2) h.scale (by decide) (by decide))
  have w6 := (w5).sub (h.t9)
  apply (w6).adjust
  · linear_combination -l.eq9
  · ring
  ring

#print axioms lowerq9

theorem lowerq10 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 10 (Q 10)
      (3/8*x.y 30*(μ*x.d)^2*x.z+5*x.a*(μ*x.d)^2- 1/3*(μ*x.d)*(μ*x.f))
      (55/1536*x.y 30^3*(μ*x.d)*x.z^3+21/64*x.y 30^2*x.a*(μ*x.d)*x.z^2+1/64*x.y 30^2*(μ*x.f)*x.z^2
     - 1/12*x.y 30*x.y 28*(μ*x.d)*x.z- 49/8*x.y 30*x.a^2*(μ*x.d)*x.z+5/12*x.y 30*x.a*(μ*x.f)*x.z
     - 2*x.y 28*x.a*(μ*x.d)- 1/3*x.y 26*(μ*x.d)*x.z- 35/3*x.a^3*(μ*x.d)+x.a^2*(μ*x.f)) := by
  have yy : Mark v μ δ I J 10 (Y 22) (0) (0) := h.tag 22
  have w0 := (yy).sub ((lowerq4 l h).mul (h.t6) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq6 l h).mul (h.t4) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq8 l h).mul (h.t2) h.scale (by decide) (by decide))
  have w3 := (w2).sub (h.t10)
  apply (w3).adjust
  · linear_combination -l.eq10
  · ring
  ring

#print axioms lowerq10

theorem lowerq11 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 11 (Q 9)
      (3/8*x.y 29*(μ*x.d)^2+5*x.b*(μ*x.d)^2- 1/3*(μ*x.d)*(μ*x.g))
      (- 27/512*x.y 30^2*x.y 29*(μ*x.d)*x.z^2+39/64*x.y 30^2*x.b*(μ*x.d)*x.z^2
     - 103/96*x.y 30*x.y 29*x.a*(μ*x.d)*x.z+47/576*x.y 30*x.y 29*(μ*x.f)*x.z
     +1/6*x.y 30*x.y 27*(μ*x.d)*x.z^2+1/4*x.y 30*x.a*x.b*(μ*x.d)*x.z- 1/24*x.y 30*x.b*(μ*x.f)*x.z
     +1/8*x.y 30*(μ*x.e)*x.z- 1/12*x.y 29*x.y 28*(μ*x.d)- 27/8*x.y 29*x.a^2*(μ*x.d)
     +7/24*x.y 29*x.a*(μ*x.f)- 2*x.y 28*x.b*(μ*x.d)+4/3*x.y 27*x.a*(μ*x.d)*x.z- 1/9*x.y 27*(μ*x.f)*x.z
     - 1/3*x.y 25*(μ*x.d)- 25*x.a^2*x.b*(μ*x.d)+5/3*x.a*x.b*(μ*x.f)- x.a*(μ*x.e)) := by
  have yy : Mark v μ δ I J 11 (Y 21) (0) (0) := h.tag 21
  have w0 := (yy).sub ((lowerq2 l h).cross (h.t9) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq4 l h).mul (h.t7) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq5 l h).cross (h.t6) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((lowerq6 l h).cross (h.t5) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((lowerq7 l h).mul (h.t4) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((lowerq8 l h).mul (h.t3) h.scale (by decide) (by decide))
  have w6 := (w5).sub ((lowerq9 l h).cross (h.t2) h.scale (by decide) (by decide))
  have w7 := (w6).sub (h.t11)
  apply (w7).adjust
  · linear_combination -l.eq11
  · ring
  ring

#print axioms lowerq11

theorem lowerq12 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 12 (Q 8)
      (- (μ*x.d)^3)
      (- 9/32*x.y 30^2*(μ*x.d)^2*x.z^2+5/2*x.y 30*x.a*(μ*x.d)^2*x.z- 1/6*x.y 30*(μ*x.d)*(μ*x.f)*x.z
     +x.y 28*(μ*x.d)^2- 2*x.a^2*(μ*x.d)^2- 4/3*x.a*(μ*x.d)*(μ*x.f)+1/9*(μ*x.f)^2) := by
  have yy : Mark v μ δ I J 12 (Y 20) (0) (0) := h.tag 20
  have w0 := (yy).sub ((lowerq10 l h).cross (h.t2) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq2 l h).cross (h.t10) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq6 l h).cross (h.t6) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((lowerq8 l h).mul (h.t4) h.scale (by decide) (by decide))
  apply (w3).adjust
  · linear_combination -l.eq12
  · ring
  ring

#print axioms lowerq12

theorem lowerq13 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 13 (Q 7)
      (3/32*x.y 30*x.y 29*(μ*x.d)^2*x.z+5/4*x.y 30*x.b*(μ*x.d)^2*x.z- 1/12*x.y 30*(μ*x.d)*(μ*x.g)*x.z
     +5/4*x.y 29*x.a*(μ*x.d)^2- 1/12*x.y 29*(μ*x.d)*(μ*x.f)- 58*x.a*x.b*(μ*x.d)^2
     +2/3*x.a*(μ*x.d)*(μ*x.g)+2/3*x.b*(μ*x.d)*(μ*x.f)- (μ*x.d)*(μ*x.e)+2/9*(μ*x.f)*(μ*x.g))
      (- 101/2048*x.y 30^3*x.y 29*(μ*x.d)*x.z^3+227/768*x.y 30^3*x.b*(μ*x.d)*x.z^3
     - 125/4608*x.y 30^3*(μ*x.g)*x.z^3+99/256*x.y 30^2*x.y 29*x.a*(μ*x.d)*x.z^2
     - 337/4608*x.y 30^2*x.y 29*(μ*x.f)*x.z^2+1/16*x.y 30^2*x.y 27*(μ*x.d)*x.z^3
     - 487/32*x.y 30^2*x.a*x.b*(μ*x.d)*x.z^2+25/192*x.y 30^2*x.a*(μ*x.g)*x.z^2
     +23/192*x.y 30^2*x.b*(μ*x.f)*x.z^2- 21/128*x.y 30^2*(μ*x.e)*x.z^2
     +5/96*x.y 30*x.y 29*x.y 28*(μ*x.d)*x.z- 53/96*x.y 30*x.y 29*x.a^2*(μ*x.d)*x.z
     - 23/288*x.y 30*x.y 29*x.a*(μ*x.f)*x.z- 13/12*x.y 30*x.y 28*x.b*(μ*x.d)*x.z
     +7/72*x.y 30*x.y 28*(μ*x.g)*x.z- 1/3*x.y 30*x.y 27*x.a*(μ*x.d)*x.z^2
     +1/12*x.y 30*x.y 27*(μ*x.f)*x.z^2- 1/12*x.y 30*x.y 25*(μ*x.d)*x.z
     +123/4*x.y 30*x.a^2*x.b*(μ*x.d)*x.z- 5/24*x.y 30*x.a^2*(μ*x.g)*x.z
     +1/12*x.y 30*x.a*x.b*(μ*x.f)*x.z+1/8*x.y 30*x.a*(μ*x.e)*x.z- 13/12*x.y 29*x.y 28*x.a*(μ*x.d)
     +7/72*x.y 29*x.y 28*(μ*x.f)- 1/12*x.y 29*x.y 26*(μ*x.d)*x.z- 5/12*x.y 29*x.a^3*(μ*x.d)
     +5/24*x.y 29*x.a^2*(μ*x.f)+46*x.y 28*x.a*x.b*(μ*x.d)- 1/3*x.y 28*x.a*(μ*x.g)
     - 1/3*x.y 28*x.b*(μ*x.f)+1/2*x.y 28*(μ*x.e)- 4/3*x.y 27*x.a^2*(μ*x.d)*x.z
     +2/9*x.y 27*x.a*(μ*x.f)*x.z+2/3*x.y 26*x.b*(μ*x.d)*x.z- 1/9*x.y 26*(μ*x.g)*x.z
     +2/3*x.y 25*x.a*(μ*x.d)- 1/9*x.y 25*(μ*x.f)+322/3*x.a^3*x.b*(μ*x.d)+1/9*x.a^3*(μ*x.g)
     - 3*x.a^2*x.b*(μ*x.f)+3/2*x.a^2*(μ*x.e)) := by
  have yy : Mark v μ δ I J 13 (Y 19) (0) (0) := h.tag 19
  have w0 := (yy).sub ((lowerq10 l h).mul (h.t3) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq11 l h).mul (h.t2) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq2 l h).mul (h.t11) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((lowerq3 l h).mul (h.t10) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((lowerq4 l h).mul (h.t9) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((lowerq6 l h).mul (h.t7) h.scale (by decide) (by decide))
  have w6 := (w5).sub ((lowerq7 l h).mul (h.t6) h.scale (by decide) (by decide))
  have w7 := (w6).sub ((lowerq8 l h).mul (h.t5) h.scale (by decide) (by decide))
  have w8 := (w7).sub ((lowerq9 l h).mul (h.t4) h.scale (by decide) (by decide))
  apply (w8).adjust
  · linear_combination -l.eq13
  · ring
  ring

#print axioms lowerq13

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 7300000
set_option maxRecDepth 38000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}
variable [chK : CharZero K]
include chK
theorem lowerq14 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 14 (Q 6)
      (- 1/4*x.y 30*(μ*x.d)^3*x.z- 14*x.a*(μ*x.d)^3+(μ*x.d)^2*(μ*x.f))
      (- 41/512*x.y 30^3*(μ*x.d)^2*x.z^3- 349/64*x.y 30^2*x.a*(μ*x.d)^2*x.z^2
     +59/192*x.y 30^2*(μ*x.d)*(μ*x.f)*x.z^2+1/4*x.y 30*x.y 28*(μ*x.d)^2*x.z
     +101/8*x.y 30*x.a^2*(μ*x.d)^2*x.z- 7/12*x.y 30*x.a*(μ*x.d)*(μ*x.f)*x.z- 1/72*x.y 30*(μ*x.f)^2*x.z
     +18*x.y 28*x.a*(μ*x.d)^2- x.y 28*(μ*x.d)*(μ*x.f)+33*x.a^3*(μ*x.d)^2+x.a^2*(μ*x.d)*(μ*x.f)
     - 1/3*x.a*(μ*x.f)^2) := by
  have yy : Mark v μ δ I J 14 (Y 18) (0) (0) := h.tag 18
  have w0 := (yy).sub ((lowerq10 l h).mul (h.t4) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq12 l h).mul (h.t2) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq4 l h).mul (h.t10) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((lowerq8 l h).mul (h.t6) h.scale (by decide) (by decide))
  apply (w3).adjust
  · linear_combination -l.eq14
  · ring
  ring

#print axioms lowerq14

theorem lowerq15 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 15 (Q 5)
      (- 1/4*x.y 29*(μ*x.d)^3- 14*x.b*(μ*x.d)^3+(μ*x.d)^2*(μ*x.g))
      (- 39/512*x.y 30^2*x.y 29*(μ*x.d)^2*x.z^2- 369/64*x.y 30^2*x.b*(μ*x.d)^2*x.z^2
     +21/64*x.y 30^2*(μ*x.d)*(μ*x.g)*x.z^2- 97/32*x.y 30*x.y 29*x.a*(μ*x.d)^2*x.z
     +25/96*x.y 30*x.y 29*(μ*x.d)*(μ*x.f)*x.z+9/4*x.y 30*x.a*x.b*(μ*x.d)^2*x.z
     - 1/4*x.y 30*x.a*(μ*x.d)*(μ*x.g)*x.z+1/4*x.y 30*x.b*(μ*x.d)*(μ*x.f)*x.z
     - 1/8*x.y 30*(μ*x.d)*(μ*x.e)*x.z+1/4*x.y 29*x.y 28*(μ*x.d)^2+25/8*x.y 29*x.a^2*(μ*x.d)^2
     - 5/12*x.y 29*x.a*(μ*x.d)*(μ*x.f)+1/72*x.y 29*(μ*x.f)^2+18*x.y 28*x.b*(μ*x.d)^2
     - x.y 28*(μ*x.d)*(μ*x.g)+4*x.y 27*x.a*(μ*x.d)^2*x.z- 1/3*x.y 27*(μ*x.d)*(μ*x.f)*x.z
     +303*x.a^2*x.b*(μ*x.d)^2- 3*x.a^2*(μ*x.d)*(μ*x.g)- 26*x.a*x.b*(μ*x.d)*(μ*x.f)
     +5*x.a*(μ*x.d)*(μ*x.e)+1/3*x.b*(μ*x.f)^2- 1/3*(μ*x.e)*(μ*x.f)) := by
  have yy : Mark v μ δ I J 15 (Y 17) (0) (0) := h.tag 17
  have w0 := (yy).sub ((lowerq10 l h).cross (h.t5) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq11 l h).mul (h.t4) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq12 l h).mul (h.t3) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((lowerq13 l h).cross (h.t2) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((lowerq4 l h).mul (h.t11) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((lowerq5 l h).cross (h.t10) h.scale (by decide) (by decide))
  have w6 := (w5).sub ((lowerq6 l h).cross (h.t9) h.scale (by decide) (by decide))
  have w7 := (w6).sub ((lowerq8 l h).mul (h.t7) h.scale (by decide) (by decide))
  have w8 := (w7).sub ((lowerq9 l h).cross (h.t6) h.scale (by decide) (by decide))
  apply (w8).adjust
  · linear_combination -l.eq15
  · ring
  ring

#print axioms lowerq15

theorem lowerq16 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 16 (Q 4)
      ((μ*x.d)^4)
      (9/32*x.y 30^2*(μ*x.d)^3*x.z^2- 7/2*x.y 30*x.a*(μ*x.d)^3*x.z+1/4*x.y 30*(μ*x.d)^2*(μ*x.f)*x.z
     - x.y 28*(μ*x.d)^3+74*x.a^2*(μ*x.d)^3- 10*x.a*(μ*x.d)^2*(μ*x.f)+1/3*(μ*x.d)*(μ*x.f)^2) := by
  have yy : Mark v μ δ I J 16 (Y 16) (0) (0) := h.tag 16
  have w0 := (yy).sub ((lowerq10 l h).cross (h.t6) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq12 l h).mul (h.t4) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq14 l h).cross (h.t2) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((lowerq6 l h).cross (h.t10) h.scale (by decide) (by decide))
  apply (w3).adjust
  · linear_combination -l.eq16
  · ring
  ring

#print axioms lowerq16

theorem lowerq17 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 17 (Q 3)
      (- 31/96*x.y 30*x.y 29*(μ*x.d)^3*x.z- 7/4*x.y 30*x.b*(μ*x.d)^3*x.z+1/8*x.y 30*(μ*x.d)^2*(μ*x.g)*x.z
     - 7/4*x.y 29*x.a*(μ*x.d)^3+1/8*x.y 29*(μ*x.d)^2*(μ*x.f)+1/3*x.y 27*(μ*x.d)^3*x.z
     +230*x.a*x.b*(μ*x.d)^3- 13*x.a*(μ*x.d)^2*(μ*x.g)- 13*x.b*(μ*x.d)^2*(μ*x.f)+3/2*(μ*x.d)^2*(μ*x.e)
     +2/3*(μ*x.d)*(μ*x.f)*(μ*x.g))
      (385/2048*x.y 30^3*x.y 29*(μ*x.d)^2*x.z^3+163/256*x.y 30^3*x.b*(μ*x.d)^2*x.z^3
     - 19/384*x.y 30^3*(μ*x.d)*(μ*x.g)*x.z^3+817/256*x.y 30^2*x.y 29*x.a*(μ*x.d)^2*x.z^2
     - 19/96*x.y 30^2*x.y 29*(μ*x.d)*(μ*x.f)*x.z^2- 27/128*x.y 30^2*x.y 27*(μ*x.d)^2*x.z^3
     +2547/32*x.y 30^2*x.a*x.b*(μ*x.d)^2*x.z^2- 47/16*x.y 30^2*x.a*(μ*x.d)*(μ*x.g)*x.z^2
     - 23/8*x.y 30^2*x.b*(μ*x.d)*(μ*x.f)*x.z^2+5/16*x.y 30^2*(μ*x.d)*(μ*x.e)*x.z^2
     +1/16*x.y 30^2*(μ*x.f)*(μ*x.g)*x.z^2- 19/64*x.y 30*x.y 29*x.y 28*(μ*x.d)^2*x.z
     +331/32*x.y 30*x.y 29*x.a^2*(μ*x.d)^2*x.z- 2/3*x.y 30*x.y 29*x.a*(μ*x.d)*(μ*x.f)*x.z
     - 1/288*x.y 30*x.y 29*(μ*x.f)^2*x.z- 17/8*x.y 30*x.y 28*x.b*(μ*x.d)^2*x.z
     +1/6*x.y 30*x.y 28*(μ*x.d)*(μ*x.g)*x.z- 33/8*x.y 30*x.y 27*x.a*(μ*x.d)^2*x.z^2
     +1/4*x.y 30*x.y 27*(μ*x.d)*(μ*x.f)*x.z^2+3/8*x.y 30*x.y 25*(μ*x.d)^2*x.z
     - 831/4*x.y 30*x.a^2*x.b*(μ*x.d)^2*x.z+17/2*x.y 30*x.a^2*(μ*x.d)*(μ*x.g)*x.z
     +10*x.y 30*x.a*x.b*(μ*x.d)*(μ*x.f)*x.z- x.y 30*x.a*(μ*x.d)*(μ*x.e)*x.z
     - 1/3*x.y 30*x.a*(μ*x.f)*(μ*x.g)*x.z- 1/12*x.y 30*x.b*(μ*x.f)^2*x.z
     +1/24*x.y 30*(μ*x.e)*(μ*x.f)*x.z- 17/8*x.y 29*x.y 28*x.a*(μ*x.d)^2
     +1/6*x.y 29*x.y 28*(μ*x.d)*(μ*x.f)+3/8*x.y 29*x.y 26*(μ*x.d)^2*x.z- 61/4*x.y 29*x.a^3*(μ*x.d)^2
     +2*x.y 29*x.a^2*(μ*x.d)*(μ*x.f)- 1/12*x.y 29*x.a*(μ*x.f)^2- 251*x.y 28*x.a*x.b*(μ*x.d)^2
     +28/3*x.y 28*x.a*(μ*x.d)*(μ*x.g)+28/3*x.y 28*x.b*(μ*x.d)*(μ*x.f)- x.y 28*(μ*x.d)*(μ*x.e)
     - 2/9*x.y 28*(μ*x.f)*(μ*x.g)- 19/2*x.y 27*x.a^2*(μ*x.d)^2*x.z+2/3*x.y 27*x.a*(μ*x.d)*(μ*x.f)*x.z
     +5*x.y 26*x.b*(μ*x.d)^2*x.z- 1/3*x.y 26*(μ*x.d)*(μ*x.g)*x.z+5*x.y 25*x.a*(μ*x.d)^2
     - 1/3*x.y 25*(μ*x.d)*(μ*x.f)- 1/2*x.y 23*(μ*x.d)^2*x.z- 1070*x.a^3*x.b*(μ*x.d)^2
     +52/3*x.a^3*(μ*x.d)*(μ*x.g)+104*x.a^2*x.b*(μ*x.d)*(μ*x.f)- 12*x.a^2*(μ*x.d)*(μ*x.e)
     - 4/3*x.a^2*(μ*x.f)*(μ*x.g)- 2*x.a*x.b*(μ*x.f)^2+x.a*(μ*x.e)*(μ*x.f)) := by
  have yy : Mark v μ δ I J 17 (Y 15) (0) (0) := h.tag 15
  have w0 := (yy).sub ((lowerq10 l h).mul (h.t7) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq11 l h).mul (h.t6) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq12 l h).mul (h.t5) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((lowerq13 l h).mul (h.t4) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((lowerq14 l h).mul (h.t3) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((lowerq15 l h).mul (h.t2) h.scale (by decide) (by decide))
  have w6 := (w5).sub ((lowerq6 l h).mul (h.t11) h.scale (by decide) (by decide))
  have w7 := (w6).sub ((lowerq7 l h).mul (h.t10) h.scale (by decide) (by decide))
  have w8 := (w7).sub ((lowerq8 l h).mul (h.t9) h.scale (by decide) (by decide))
  apply (w8).adjust
  · linear_combination -l.eq17
  · ring
  ring

#print axioms lowerq17

theorem lowerq18 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 18 (Q 2)
      (1/8*x.y 30*(μ*x.d)^4*x.z+23*x.a*(μ*x.d)^4- 5/3*(μ*x.d)^3*(μ*x.f))
      (197/1536*x.y 30^3*(μ*x.d)^3*x.z^3+671/64*x.y 30^2*x.a*(μ*x.d)^3*x.z^2
     - 5/8*x.y 30^2*(μ*x.d)^2*(μ*x.f)*x.z^2- 5/12*x.y 30*x.y 28*(μ*x.d)^3*x.z
     - 243/8*x.y 30*x.a^2*(μ*x.d)^3*x.z+2*x.y 30*x.a*(μ*x.d)^2*(μ*x.f)*x.z- 34*x.y 28*x.a*(μ*x.d)^3
     +2*x.y 28*(μ*x.d)^2*(μ*x.f)+1/3*x.y 26*(μ*x.d)^3*x.z- 649/3*x.a^3*(μ*x.d)^3
     +24*x.a^2*(μ*x.d)^2*(μ*x.f)- 1/27*(μ*x.f)^3) := by
  have yy : Mark v μ δ I J 18 (Y 14) (0) (0) := h.tag 14
  have w0 := (yy).sub ((lowerq12 l h).mul (h.t6) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq14 l h).mul (h.t4) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq16 l h).mul (h.t2) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((lowerq8 l h).mul (h.t10) h.scale (by decide) (by decide))
  apply (w3).adjust
  · linear_combination -l.eq18
  · ring
  ring

#print axioms lowerq18

theorem lowerq19 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 19 (Q 1)
      (1/8*x.y 29*(μ*x.d)^4+23*x.b*(μ*x.d)^4- 5/3*(μ*x.d)^3*(μ*x.g))
      (421/1536*x.y 30^2*x.y 29*(μ*x.d)^3*x.z^2+685/64*x.y 30^2*x.b*(μ*x.d)^3*x.z^2
     - 41/64*x.y 30^2*(μ*x.d)^2*(μ*x.g)*x.z^2+259/96*x.y 30*x.y 29*x.a*(μ*x.d)^3*x.z
     - 53/192*x.y 30*x.y 29*(μ*x.d)^2*(μ*x.f)*x.z- 1/4*x.y 30*x.y 27*(μ*x.d)^3*x.z^2
     - 101/4*x.y 30*x.a*x.b*(μ*x.d)^3*x.z+5/4*x.y 30*x.a*(μ*x.d)^2*(μ*x.g)*x.z
     +3/8*x.y 30*x.b*(μ*x.d)^2*(μ*x.f)*x.z- 5/12*x.y 29*x.y 28*(μ*x.d)^3- 41/8*x.y 29*x.a^2*(μ*x.d)^3
     +3/8*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)- 34*x.y 28*x.b*(μ*x.d)^3+2*x.y 28*(μ*x.d)^2*(μ*x.g)
     - 10/3*x.y 27*x.a*(μ*x.d)^3*x.z+1/3*x.y 27*(μ*x.d)^2*(μ*x.f)*x.z+1/3*x.y 25*(μ*x.d)^3
     - 563*x.a^2*x.b*(μ*x.d)^3+15*x.a^2*(μ*x.d)^2*(μ*x.g)+49*x.a*x.b*(μ*x.d)^2*(μ*x.f)
     - 1/9*(μ*x.f)^2*(μ*x.g)) := by
  have yy : Mark v μ δ I J 19 (Y 13) (0) (0) := h.tag 13
  have w0 := (yy).sub ((lowerq10 l h).cross (h.t9) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq12 l h).mul (h.t7) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq13 l h).cross (h.t6) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((lowerq14 l h).cross (h.t5) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((lowerq15 l h).mul (h.t4) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((lowerq16 l h).mul (h.t3) h.scale (by decide) (by decide))
  have w6 := (w5).sub ((lowerq17 l h).cross (h.t2) h.scale (by decide) (by decide))
  have w7 := (w6).sub ((lowerq8 l h).mul (h.t11) h.scale (by decide) (by decide))
  have w8 := (w7).sub ((lowerq9 l h).cross (h.t10) h.scale (by decide) (by decide))
  apply (w8).adjust
  · linear_combination -l.eq19
  · ring
  ring

#print axioms lowerq19

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
