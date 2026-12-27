import SecondPoleLinkPeakExtraOcticLong2

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 7300000
set_option maxRecDepth 38000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}
variable [chK : CharZero K]
include chK
theorem lowerq20 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 20 (Q 0)
      (- (μ*x.d)^5)
      (- 17/64*x.y 30^2*(μ*x.d)^4*x.z^2+9/4*x.y 30*x.a*(μ*x.d)^4*x.z- 1/6*x.y 30*(μ*x.d)^3*(μ*x.f)*x.z
     +x.y 28*(μ*x.d)^4- 65*x.a^2*(μ*x.d)^4+28/3*x.a*(μ*x.d)^3*(μ*x.f)- 1/3*(μ*x.d)^2*(μ*x.f)^2) := by
  have yy : Mark v μ δ I J 20 (Y 12) (0) (0) := h.tag 12
  have w0 := (yy).sub ((lowerq10 l h).cross (h.t10) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq14 l h).cross (h.t6) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq16 l h).mul (h.t4) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((lowerq18 l h).cross (h.t2) h.scale (by decide) (by decide))
  apply (w3).adjust
  · linear_combination -l.eq20
  · ring
  ring

#print axioms lowerq20

theorem lowero21 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 21 (O 11)
      (7/12*x.y 30*x.y 29*(μ*x.d)^4*x.z- 2/3*x.y 27*(μ*x.d)^4*x.z- 240*x.a*x.b*(μ*x.d)^4
     +40/3*x.a*(μ*x.d)^3*(μ*x.g)+40/3*x.b*(μ*x.d)^3*(μ*x.f)- 2*(μ*x.d)^3*(μ*x.e)
     - 2/3*(μ*x.d)^2*(μ*x.f)*(μ*x.g))
      (- 105/256*x.y 30^3*x.y 29*(μ*x.d)^3*x.z^3- 245/192*x.y 30^3*x.b*(μ*x.d)^3*x.z^3
     +35/384*x.y 30^3*(μ*x.d)^2*(μ*x.g)*x.z^3- 889/192*x.y 30^2*x.y 29*x.a*(μ*x.d)^3*x.z^2
     +119/384*x.y 30^2*x.y 29*(μ*x.d)^2*(μ*x.f)*x.z^2+7/16*x.y 30^2*x.y 27*(μ*x.d)^3*x.z^3
     - 405/4*x.y 30^2*x.a*x.b*(μ*x.d)^3*x.z^2+75/16*x.y 30^2*x.a*(μ*x.d)^2*(μ*x.g)*x.z^2
     +75/16*x.y 30^2*x.b*(μ*x.d)^2*(μ*x.f)*x.z^2- 27/64*x.y 30^2*(μ*x.d)^2*(μ*x.e)*x.z^2
     - 7/32*x.y 30^2*(μ*x.d)*(μ*x.f)*(μ*x.g)*x.z^2+21/32*x.y 30*x.y 29*x.y 28*(μ*x.d)^3*x.z
     - 91/6*x.y 30*x.y 29*x.a^2*(μ*x.d)^3*x.z+7/3*x.y 30*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)*x.z
     - 7/72*x.y 30*x.y 29*(μ*x.d)*(μ*x.f)^2*x.z+49/12*x.y 30*x.y 28*x.b*(μ*x.d)^3*x.z
     - 7/24*x.y 30*x.y 28*(μ*x.d)^2*(μ*x.g)*x.z+5*x.y 30*x.y 27*x.a*(μ*x.d)^3*x.z^2
     - 1/3*x.y 30*x.y 27*(μ*x.d)^2*(μ*x.f)*x.z^2- 3/4*x.y 30*x.y 25*(μ*x.d)^3*x.z
     +345*x.y 30*x.a^2*x.b*(μ*x.d)^3*x.z- 25/2*x.y 30*x.a^2*(μ*x.d)^2*(μ*x.g)*x.z
     - 20*x.y 30*x.a*x.b*(μ*x.d)^2*(μ*x.f)*x.z+9/4*x.y 30*x.a*(μ*x.d)^2*(μ*x.e)*x.z
     +1/6*x.y 30*x.a*(μ*x.d)*(μ*x.f)*(μ*x.g)*x.z- 1/8*x.y 30*(μ*x.d)*(μ*x.e)*(μ*x.f)*x.z
     +1/24*x.y 30*(μ*x.f)^2*(μ*x.g)*x.z+49/12*x.y 29*x.y 28*x.a*(μ*x.d)^3
     - 7/24*x.y 29*x.y 28*(μ*x.d)^2*(μ*x.f)- 3/4*x.y 29*x.y 26*(μ*x.d)^3*x.z+25*x.y 29*x.a^3*(μ*x.d)^3
     - 5/2*x.y 29*x.a^2*(μ*x.d)^2*(μ*x.f)+1/216*x.y 29*(μ*x.f)^3+330*x.y 28*x.a*x.b*(μ*x.d)^3
     - 15*x.y 28*x.a*(μ*x.d)^2*(μ*x.g)- 15*x.y 28*x.b*(μ*x.d)^2*(μ*x.f)+3/2*x.y 28*(μ*x.d)^2*(μ*x.e)
     +2/3*x.y 28*(μ*x.d)*(μ*x.f)*(μ*x.g)+52/3*x.y 27*x.a^2*(μ*x.d)^3*x.z
     - 8/3*x.y 27*x.a*(μ*x.d)^2*(μ*x.f)*x.z+1/9*x.y 27*(μ*x.d)*(μ*x.f)^2*x.z
     - 14/3*x.y 26*x.b*(μ*x.d)^3*x.z+1/3*x.y 26*(μ*x.d)^2*(μ*x.g)*x.z- 14/3*x.y 25*x.a*(μ*x.d)^3
     +1/3*x.y 25*(μ*x.d)^2*(μ*x.f)+x.y 23*(μ*x.d)^3*x.z+6080/3*x.a^3*x.b*(μ*x.d)^3
     - 100/3*x.a^3*(μ*x.d)^2*(μ*x.g)- 300*x.a^2*x.b*(μ*x.d)^2*(μ*x.f)+9*x.a^2*(μ*x.d)^2*(μ*x.e)
     +2*x.a^2*(μ*x.d)*(μ*x.f)*(μ*x.g)+40/3*x.a*x.b*(μ*x.d)*(μ*x.f)^2- 3*x.a*(μ*x.d)*(μ*x.e)*(μ*x.f)
     +1/9*x.a*(μ*x.f)^2*(μ*x.g)- 5/27*x.b*(μ*x.f)^3+1/6*(μ*x.e)*(μ*x.f)^2) := by
  have yy : Mark v μ δ I J 21 (Y 11) (0) (0) := h.tag 11
  have w0 := (yy).sub ((lowerq10 l h).mul (h.t11) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq11 l h).mul (h.t10) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq12 l h).mul (h.t9) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((lowerq14 l h).mul (h.t7) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((lowerq15 l h).mul (h.t6) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((lowerq16 l h).mul (h.t5) h.scale (by decide) (by decide))
  have w6 := (w5).sub ((lowerq17 l h).mul (h.t4) h.scale (by decide) (by decide))
  have w7 := (w6).sub ((lowerq18 l h).mul (h.t3) h.scale (by decide) (by decide))
  have w8 := (w7).sub ((lowerq19 l h).mul (h.t2) h.scale (by decide) (by decide))
  apply (w8).adjust
  · linear_combination -l.eq21
  · ring
  ring

#print axioms lowero21

theorem lowero22 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 22 (O 10)
      (- 32*x.a*(μ*x.d)^5+7/3*(μ*x.d)^4*(μ*x.f))
      (- 35/192*x.y 30^3*(μ*x.d)^4*x.z^3- 15*x.y 30^2*x.a*(μ*x.d)^4*x.z^2
     +29/32*x.y 30^2*(μ*x.d)^3*(μ*x.f)*x.z^2+7/12*x.y 30*x.y 28*(μ*x.d)^4*x.z
     +65*x.y 30*x.a^2*(μ*x.d)^4*x.z- 37/6*x.y 30*x.a*(μ*x.d)^3*(μ*x.f)*x.z
     +1/8*x.y 30*(μ*x.d)^2*(μ*x.f)^2*x.z+50*x.y 28*x.a*(μ*x.d)^4- 3*x.y 28*(μ*x.d)^3*(μ*x.f)
     - 2/3*x.y 26*(μ*x.d)^4*x.z+1280/3*x.a^3*(μ*x.d)^4- 94*x.a^2*(μ*x.d)^3*(μ*x.f)
     +7*x.a*(μ*x.d)^2*(μ*x.f)^2- 5/27*(μ*x.d)*(μ*x.f)^3) := by
  have yy : Mark v μ δ I J 22 (Y 10) (0) (0) := h.tag 10
  have w0 := (yy).sub ((lowerq12 l h).mul (h.t10) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq16 l h).mul (h.t6) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq18 l h).mul (h.t4) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((lowerq20 l h).mul (h.t2) h.scale (by decide) (by decide))
  apply (w3).adjust
  · linear_combination -l.eq22
  · ring
  ring

#print axioms lowero22

theorem lowero23 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 23 (O 9)
      (- 32*x.b*(μ*x.d)^5+7/3*(μ*x.d)^4*(μ*x.g))
      (- 21/64*x.y 30^2*x.y 29*(μ*x.d)^4*x.z^2- 15*x.y 30^2*x.b*(μ*x.d)^4*x.z^2
     +29/32*x.y 30^2*(μ*x.d)^3*(μ*x.g)*x.z^2+7/2*x.y 30*x.y 29*x.a*(μ*x.d)^4*x.z
     - 7/72*x.y 30*x.y 29*(μ*x.d)^3*(μ*x.f)*x.z+1/3*x.y 30*x.y 27*(μ*x.d)^4*x.z^2
     - 10*x.y 30*x.a*x.b*(μ*x.d)^4*x.z+1/2*x.y 30*x.a*(μ*x.d)^3*(μ*x.g)*x.z
     +5/3*x.y 30*x.b*(μ*x.d)^3*(μ*x.f)*x.z- 1/2*x.y 30*(μ*x.d)^3*(μ*x.e)*x.z
     - 1/12*x.y 30*(μ*x.d)^2*(μ*x.f)*(μ*x.g)*x.z+7/12*x.y 29*x.y 28*(μ*x.d)^4
     +15*x.y 29*x.a^2*(μ*x.d)^4- 5/3*x.y 29*x.a*(μ*x.d)^3*(μ*x.f)+1/24*x.y 29*(μ*x.d)^2*(μ*x.f)^2
     +50*x.y 28*x.b*(μ*x.d)^4- 3*x.y 28*(μ*x.d)^3*(μ*x.g)- 4*x.y 27*x.a*(μ*x.d)^4*x.z
     +1/9*x.y 27*(μ*x.d)^3*(μ*x.f)*x.z- 2/3*x.y 25*(μ*x.d)^4+160*x.a^2*x.b*(μ*x.d)^4
     - 122/3*x.a^2*(μ*x.d)^3*(μ*x.g)- 280/3*x.a*x.b*(μ*x.d)^3*(μ*x.f)- 16*x.a*(μ*x.d)^3*(μ*x.e)
     +34/3*x.a*(μ*x.d)^2*(μ*x.f)*(μ*x.g)+5*x.b*(μ*x.d)^2*(μ*x.f)^2+(μ*x.d)^2*(μ*x.e)*(μ*x.f)
     - 5/9*(μ*x.d)*(μ*x.f)^2*(μ*x.g)) := by
  have yy : Mark v μ δ I J 23 (Y 9) (0) (0) := h.tag 9
  have w0 := (yy).sub ((lowerq12 l h).mul (h.t11) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq13 l h).cross (h.t10) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq14 l h).cross (h.t9) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((lowerq16 l h).mul (h.t7) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((lowerq17 l h).cross (h.t6) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((lowerq18 l h).cross (h.t5) h.scale (by decide) (by decide))
  have w6 := (w5).sub ((lowerq19 l h).mul (h.t4) h.scale (by decide) (by decide))
  have w7 := (w6).sub ((lowerq20 l h).mul (h.t3) h.scale (by decide) (by decide))
  apply (w7).adjust
  · linear_combination -l.eq23
  · ring
  ring

#print axioms lowero23

theorem lowero24 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 24 (O 8)
      ((μ*x.d)^6)
      (15/64*x.y 30^2*(μ*x.d)^5*x.z^2- 43/4*x.y 30*x.a*(μ*x.d)^5*x.z+19/24*x.y 30*(μ*x.d)^4*(μ*x.f)*x.z
     - x.y 28*(μ*x.d)^5- 57*x.a^2*(μ*x.d)^5+17/3*x.a*(μ*x.d)^4*(μ*x.f)- 1/9*(μ*x.d)^3*(μ*x.f)^2) := by
  have yy : Mark v μ δ I J 24 (Y 8) (0) (0) := h.tag 8
  have w0 := (yy).sub ((lowerq14 l h).cross (h.t10) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq18 l h).cross (h.t6) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq20 l h).mul (h.t4) h.scale (by decide) (by decide))
  apply (w2).adjust
  · linear_combination -l.eq24
  · ring
  ring

#print axioms lowero24

theorem lowero25 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 25 (O 7)
      (- 7/24*x.y 30*x.y 29*(μ*x.d)^5*x.z- 8*x.y 30*x.b*(μ*x.d)^5*x.z+7/12*x.y 30*(μ*x.d)^4*(μ*x.g)*x.z
     - 8*x.y 29*x.a*(μ*x.d)^5+7/12*x.y 29*(μ*x.d)^4*(μ*x.f)+1/3*x.y 27*(μ*x.d)^5*x.z
     - 216*x.a*x.b*(μ*x.d)^5+14*x.a*(μ*x.d)^4*(μ*x.g)+14*x.b*(μ*x.d)^4*(μ*x.f)+1/2*(μ*x.d)^4*(μ*x.e)
     - 8/9*(μ*x.d)^3*(μ*x.f)*(μ*x.g))
      (49/1024*x.y 30^3*x.y 29*(μ*x.d)^4*x.z^3- 725/128*x.y 30^3*x.b*(μ*x.d)^4*x.z^3
     +401/1152*x.y 30^3*(μ*x.d)^3*(μ*x.g)*x.z^3- 3029/384*x.y 30^2*x.y 29*x.a*(μ*x.d)^4*x.z^2
     +583/1152*x.y 30^2*x.y 29*(μ*x.d)^3*(μ*x.f)*x.z^2- 13/128*x.y 30^2*x.y 27*(μ*x.d)^4*x.z^3
     - 2005/16*x.y 30^2*x.a*x.b*(μ*x.d)^4*x.z^2+347/48*x.y 30^2*x.a*(μ*x.d)^3*(μ*x.g)*x.z^2
     +361/48*x.y 30^2*x.b*(μ*x.d)^3*(μ*x.f)*x.z^2+9/64*x.y 30^2*(μ*x.d)^3*(μ*x.e)*x.z^2
     - 5/12*x.y 30^2*(μ*x.d)^2*(μ*x.f)*(μ*x.g)*x.z^2- 7/192*x.y 30*x.y 29*x.y 28*(μ*x.d)^4*x.z
     - 1343/48*x.y 30*x.y 29*x.a^2*(μ*x.d)^4*x.z+103/18*x.y 30*x.y 29*x.a*(μ*x.d)^3*(μ*x.f)*x.z
     - 1/4*x.y 30*x.y 29*(μ*x.d)^2*(μ*x.f)^2*x.z+149/8*x.y 30*x.y 28*x.b*(μ*x.d)^4*x.z
     - 41/36*x.y 30*x.y 28*(μ*x.d)^3*(μ*x.g)*x.z+103/24*x.y 30*x.y 27*x.a*(μ*x.d)^4*x.z^2
     - 7/24*x.y 30*x.y 27*(μ*x.d)^3*(μ*x.f)*x.z^2+5/24*x.y 30*x.y 25*(μ*x.d)^4*x.z
     +665/2*x.y 30*x.a^2*x.b*(μ*x.d)^4*x.z- 103/6*x.y 30*x.a^2*(μ*x.d)^3*(μ*x.g)*x.z
     - 46/3*x.y 30*x.a*x.b*(μ*x.d)^3*(μ*x.f)*x.z- 13/4*x.y 30*x.a*(μ*x.d)^3*(μ*x.e)*x.z
     +2/3*x.y 30*x.a*(μ*x.d)^2*(μ*x.f)*(μ*x.g)*x.z- 1/2*x.y 30*x.b*(μ*x.d)^2*(μ*x.f)^2*x.z
     +1/4*x.y 30*(μ*x.d)^2*(μ*x.e)*(μ*x.f)*x.z+1/36*x.y 30*(μ*x.d)*(μ*x.f)^2*(μ*x.g)*x.z
     +149/8*x.y 29*x.y 28*x.a*(μ*x.d)^4- 41/36*x.y 29*x.y 28*(μ*x.d)^3*(μ*x.f)
     +5/24*x.y 29*x.y 26*(μ*x.d)^4*x.z+865/6*x.y 29*x.a^3*(μ*x.d)^4
     - 47/2*x.y 29*x.a^2*(μ*x.d)^3*(μ*x.f)+7/6*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)^2
     - 1/54*x.y 29*(μ*x.d)*(μ*x.f)^3+435*x.y 28*x.a*x.b*(μ*x.d)^4- 74/3*x.y 28*x.a*(μ*x.d)^3*(μ*x.g)
     - 74/3*x.y 28*x.b*(μ*x.d)^3*(μ*x.f)- 1/2*x.y 28*(μ*x.d)^3*(μ*x.e)
     +4/3*x.y 28*(μ*x.d)^2*(μ*x.f)*(μ*x.g)+329/6*x.y 27*x.a^2*(μ*x.d)^4*x.z
     - 79/9*x.y 27*x.a*(μ*x.d)^3*(μ*x.f)*x.z+1/3*x.y 27*(μ*x.d)^2*(μ*x.f)^2*x.z
     - 7*x.y 26*x.b*(μ*x.d)^4*x.z+4/9*x.y 26*(μ*x.d)^3*(μ*x.g)*x.z- 7*x.y 25*x.a*(μ*x.d)^4
     +4/9*x.y 25*(μ*x.d)^3*(μ*x.f)- 1/2*x.y 23*(μ*x.d)^4*x.z+5060*x.a^3*x.b*(μ*x.d)^4
     - 436/9*x.a^3*(μ*x.d)^3*(μ*x.g)- 2132/3*x.a^2*x.b*(μ*x.d)^3*(μ*x.f)+97*x.a^2*(μ*x.d)^3*(μ*x.e)
     +32*x.a*x.b*(μ*x.d)^2*(μ*x.f)^2- 14*x.a*(μ*x.d)^2*(μ*x.e)*(μ*x.f)
     - 2/9*x.a*(μ*x.d)*(μ*x.f)^2*(μ*x.g)- 20/27*x.b*(μ*x.d)*(μ*x.f)^3+1/2*(μ*x.d)*(μ*x.e)*(μ*x.f)^2
     +4/81*(μ*x.f)^3*(μ*x.g)) := by
  have yy : Mark v μ δ I J 25 (Y 7) (0) (0) := h.tag 7
  have w0 := (yy).sub ((lowerq14 l h).mul (h.t11) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq15 l h).mul (h.t10) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq16 l h).mul (h.t9) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((lowerq18 l h).mul (h.t7) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((lowerq19 l h).mul (h.t6) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((lowerq20 l h).mul (h.t5) h.scale (by decide) (by decide))
  apply (w5).adjust
  · linear_combination -l.eq25
  · ring
  ring

#print axioms lowero25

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
theorem lowero26 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 26 (O 6)
      (1/4*x.y 30*(μ*x.d)^6*x.z+10*x.a*(μ*x.d)^6- 2/3*(μ*x.d)^5*(μ*x.f))
      (115/768*x.y 30^3*(μ*x.d)^5*x.z^3+137/32*x.y 30^2*x.a*(μ*x.d)^5*x.z^2
     - 47/192*x.y 30^2*(μ*x.d)^4*(μ*x.f)*x.z^2- 13/24*x.y 30*x.y 28*(μ*x.d)^5*x.z
     - 117/4*x.y 30*x.a^2*(μ*x.d)^5*x.z+43/12*x.y 30*x.a*(μ*x.d)^4*(μ*x.f)*x.z
     - 1/9*x.y 30*(μ*x.d)^3*(μ*x.f)^2*x.z- 17*x.y 28*x.a*(μ*x.d)^5+x.y 28*(μ*x.d)^4*(μ*x.f)
     +1/3*x.y 26*(μ*x.d)^5*x.z+2210/3*x.a^3*(μ*x.d)^5- 455/3*x.a^2*(μ*x.d)^4*(μ*x.f)
     +92/9*x.a*(μ*x.d)^3*(μ*x.f)^2- 2/9*(μ*x.d)^2*(μ*x.f)^3) := by
  have yy : Mark v μ δ I J 26 (Y 6) (0) (0) := h.tag 6
  have w0 := (yy).sub ((lowerq16 l h).mul (h.t10) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq20 l h).mul (h.t6) h.scale (by decide) (by decide))
  apply (w1).adjust
  · linear_combination -l.eq26
  · ring
  ring

#print axioms lowero26

theorem lowero27 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 27 (O 5)
      (1/4*x.y 29*(μ*x.d)^6+10*x.b*(μ*x.d)^6- 2/3*(μ*x.d)^5*(μ*x.g))
      (199/768*x.y 30^2*x.y 29*(μ*x.d)^5*x.z^2+159/32*x.y 30^2*x.b*(μ*x.d)^5*x.z^2
     - 19/64*x.y 30^2*(μ*x.d)^4*(μ*x.g)*x.z^2- 263/48*x.y 30*x.y 29*x.a*(μ*x.d)^5*x.z
     +5/12*x.y 30*x.y 29*(μ*x.d)^4*(μ*x.f)*x.z- 5/24*x.y 30*x.y 27*(μ*x.d)^5*x.z^2
     - 111/2*x.y 30*x.a*x.b*(μ*x.d)^5*x.z+41/12*x.y 30*x.a*(μ*x.d)^4*(μ*x.g)*x.z
     +4*x.y 30*x.b*(μ*x.d)^4*(μ*x.f)*x.z+1/16*x.y 30*(μ*x.d)^4*(μ*x.e)*x.z
     - 1/4*x.y 30*(μ*x.d)^3*(μ*x.f)*(μ*x.g)*x.z- 13/24*x.y 29*x.y 28*(μ*x.d)^5
     - 3/4*x.y 29*x.a^2*(μ*x.d)^5- 1/3*x.y 29*x.a*(μ*x.d)^4*(μ*x.f)+1/36*x.y 29*(μ*x.d)^3*(μ*x.f)^2
     - 17*x.y 28*x.b*(μ*x.d)^5+x.y 28*(μ*x.d)^4*(μ*x.g)+13/3*x.y 27*x.a*(μ*x.d)^5*x.z
     - 1/3*x.y 27*(μ*x.d)^4*(μ*x.f)*x.z+1/3*x.y 25*(μ*x.d)^5+4190*x.a^2*x.b*(μ*x.d)^5
     - 697/3*x.a^2*(μ*x.d)^4*(μ*x.g)- 1672/3*x.a*x.b*(μ*x.d)^4*(μ*x.f)+59/2*x.a*(μ*x.d)^4*(μ*x.e)
     +266/9*x.a*(μ*x.d)^3*(μ*x.f)*(μ*x.g)+18*x.b*(μ*x.d)^3*(μ*x.f)^2- 7/3*(μ*x.d)^3*(μ*x.e)*(μ*x.f)
     - 8/9*(μ*x.d)^2*(μ*x.f)^2*(μ*x.g)) := by
  have yy : Mark v μ δ I J 27 (Y 5) (0) (0) := h.tag 5
  have w0 := (yy).sub ((lowerq16 l h).mul (h.t11) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq17 l h).cross (h.t10) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq18 l h).cross (h.t9) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((lowerq20 l h).mul (h.t7) h.scale (by decide) (by decide))
  apply (w3).adjust
  · linear_combination -l.eq27
  · ring
  ring

#print axioms lowero27

theorem lowero29 (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 29 (O 3)
      (1/32*x.y 30*x.y 29*(μ*x.d)^6*x.z+5/4*x.y 30*x.b*(μ*x.d)^6*x.z- 1/12*x.y 30*(μ*x.d)^5*(μ*x.g)*x.z
     +5/4*x.y 29*x.a*(μ*x.d)^6- 1/12*x.y 29*(μ*x.d)^5*(μ*x.f)+522*x.a*x.b*(μ*x.d)^6
     - 42*x.a*(μ*x.d)^5*(μ*x.g)- 42*x.b*(μ*x.d)^5*(μ*x.f)- 1/2*(μ*x.d)^5*(μ*x.e)
     +10/3*(μ*x.d)^4*(μ*x.f)*(μ*x.g))
      (- 1453/6144*x.y 30^3*x.y 29*(μ*x.d)^5*x.z^3+455/256*x.y 30^3*x.b*(μ*x.d)^5*x.z^3
     - 17/128*x.y 30^3*(μ*x.d)^4*(μ*x.g)*x.z^3+2615/768*x.y 30^2*x.y 29*x.a*(μ*x.d)^5*x.z^2
     - 209/768*x.y 30^2*x.y 29*(μ*x.d)^4*(μ*x.f)*x.z^2+107/384*x.y 30^2*x.y 27*(μ*x.d)^5*x.z^3
     +11307/32*x.y 30^2*x.a*x.b*(μ*x.d)^5*x.z^2- 1163/48*x.y 30^2*x.a*(μ*x.d)^4*(μ*x.g)*x.z^2
     - 773/32*x.y 30^2*x.b*(μ*x.d)^4*(μ*x.f)*x.z^2- 17/128*x.y 30^2*(μ*x.d)^4*(μ*x.e)*x.z^2
     +51/32*x.y 30^2*(μ*x.d)^3*(μ*x.f)*(μ*x.g)*x.z^2+33/64*x.y 30*x.y 29*x.y 28*(μ*x.d)^5*x.z
     +1043/32*x.y 30*x.y 29*x.a^2*(μ*x.d)^5*x.z- 99/16*x.y 30*x.y 29*x.a*(μ*x.d)^4*(μ*x.f)*x.z
     +41/144*x.y 30*x.y 29*(μ*x.d)^3*(μ*x.f)^2*x.z- 45/8*x.y 30*x.y 28*x.b*(μ*x.d)^5*x.z
     +5/12*x.y 30*x.y 28*(μ*x.d)^4*(μ*x.g)*x.z- 71/24*x.y 30*x.y 27*x.a*(μ*x.d)^5*x.z^2
     +1/4*x.y 30*x.y 27*(μ*x.d)^4*(μ*x.f)*x.z^2- 1/3*x.y 30*x.y 25*(μ*x.d)^5*x.z
     - 3851/4*x.y 30*x.a^2*x.b*(μ*x.d)^5*x.z+395/6*x.y 30*x.a^2*(μ*x.d)^4*(μ*x.g)*x.z
     +449/6*x.y 30*x.a*x.b*(μ*x.d)^4*(μ*x.f)*x.z+9/8*x.y 30*x.a*(μ*x.d)^4*(μ*x.e)*x.z
     - 85/18*x.y 30*x.a*(μ*x.d)^3*(μ*x.f)*(μ*x.g)*x.z- 1/2*x.y 30*x.b*(μ*x.d)^3*(μ*x.f)^2*x.z
     - 1/12*x.y 30*(μ*x.d)^3*(μ*x.e)*(μ*x.f)*x.z+1/72*x.y 30*(μ*x.d)^2*(μ*x.f)^2*(μ*x.g)*x.z
     - 45/8*x.y 29*x.y 28*x.a*(μ*x.d)^5+5/12*x.y 29*x.y 28*(μ*x.d)^4*(μ*x.f)
     - 1/3*x.y 29*x.y 26*(μ*x.d)^5*x.z- 1475/12*x.y 29*x.a^3*(μ*x.d)^5
     +251/12*x.y 29*x.a^2*(μ*x.d)^4*(μ*x.f)- 19/18*x.y 29*x.a*(μ*x.d)^3*(μ*x.f)^2
     +1/72*x.y 29*(μ*x.d)^2*(μ*x.f)^3- 1/3*x.y 28*x.y 27*(μ*x.d)^5*x.z- 1143*x.y 28*x.a*x.b*(μ*x.d)^5
     +78*x.y 28*x.a*(μ*x.d)^4*(μ*x.g)+78*x.y 28*x.b*(μ*x.d)^4*(μ*x.f)+1/2*x.y 28*(μ*x.d)^4*(μ*x.e)
     - 46/9*x.y 28*(μ*x.d)^3*(μ*x.f)*(μ*x.g)- 79/2*x.y 27*x.a^2*(μ*x.d)^5*x.z
     +22/3*x.y 27*x.a*(μ*x.d)^4*(μ*x.f)*x.z- 1/3*x.y 27*(μ*x.d)^3*(μ*x.f)^2*x.z
     +4*x.y 26*x.b*(μ*x.d)^5*x.z- 1/3*x.y 26*(μ*x.d)^4*(μ*x.g)*x.z+4*x.y 25*x.a*(μ*x.d)^5
     - 1/3*x.y 25*(μ*x.d)^4*(μ*x.f)+1/2*x.y 23*(μ*x.d)^5*x.z- 12238*x.a^3*x.b*(μ*x.d)^5
     +1420/3*x.a^3*(μ*x.d)^4*(μ*x.g)+1934*x.a^2*x.b*(μ*x.d)^4*(μ*x.f)- 65/2*x.a^2*(μ*x.d)^4*(μ*x.e)
     - 50*x.a^2*(μ*x.d)^3*(μ*x.f)*(μ*x.g)- 220/3*x.a*x.b*(μ*x.d)^3*(μ*x.f)^2
     +14/3*x.a*(μ*x.d)^3*(μ*x.e)*(μ*x.f)- x.a*(μ*x.d)^2*(μ*x.f)^2*(μ*x.g)- 1/9*x.b*(μ*x.d)^2*(μ*x.f)^3
     - 1/6*(μ*x.d)^2*(μ*x.e)*(μ*x.f)^2+4/27*(μ*x.d)*(μ*x.f)^3*(μ*x.g)) := by
  have yy : Mark v μ δ I J 29 (Y 3) (0) (0) := h.tag 3
  have w0 := (yy).sub ((lowerq18 l h).mul (h.t11) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((lowerq19 l h).mul (h.t10) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((lowerq20 l h).mul (h.t9) h.scale (by decide) (by decide))
  apply (w2).adjust
  · linear_combination -l.eq29
  · ring
  ring

#print axioms lowero29

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
