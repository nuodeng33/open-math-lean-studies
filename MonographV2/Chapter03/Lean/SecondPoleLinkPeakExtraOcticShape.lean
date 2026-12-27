import SecondPoleLinkPeakExtraOcticSeeds

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 7300000
set_option maxRecDepth 38000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}
variable [chK : CharZero K]
include chK
theorem Data.v2 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 2 (V 6)
      (1/4*x.y 30*x.z- 2*x.a)
      (0) := by
  have yy : Mark v μ δ I J 2 (Y 30) (x.y 30*x.z) (0) := h.tag 30
  have w0 := (yy).sub ((h.t2).times h.two)
  apply (w0).adjust
  · linear_combination -h.source.eq2
  · ring
  ring

#print axioms Data.v2

theorem Data.w2 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 2 (W 2)
      (1/8*x.y 30*x.z+3*x.a)
      (0) := by
  have w0 := (h.t2).sub (h.v2)
  apply (w0).adjust
  · linear_combination -h.source.lo2
  · ring
  ring

#print axioms Data.w2

theorem Data.v3 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 3 (V 5)
      (1/4*x.y 29- 2*x.b)
      (0) := by
  have yy : Mark v μ δ I J 3 (Y 29) (x.y 29) (0) := h.tag 29
  have w0 := (yy).sub ((h.t3).times h.two)
  apply (w0).adjust
  · linear_combination -h.source.eq3
  · ring
  ring

#print axioms Data.v3

theorem Data.w3 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 3 (W 1)
      (1/8*x.y 29+3*x.b)
      (0) := by
  have w0 := (h.t3).sub (h.v3)
  apply (w0).adjust
  · linear_combination -h.source.lo3
  · ring
  ring

#print axioms Data.w3

theorem Data.v4 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 4 (V 4)
      (- 2*(μ*x.d))
      (- 21/64*x.y 30^2*x.z^2+1/4*x.y 30*x.a*x.z+x.y 28+3*x.a^2) := by
  have yy : Mark v μ δ I J 4 (Y 28) (0) (x.y 28) := h.tag 28
  have w0 := (yy).sub ((h.t2).cross (h.t2) h.scale (by decide) (by decide))
  have w1 := (w0).sub (((h.t2).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w2 := (w1).sub ((h.t4).times h.two)
  apply (w2).adjust
  · linear_combination -h.source.eq4
  · ring
  ring

#print axioms Data.v4

theorem Data.w4 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 4 (W 0)
      (3*(μ*x.d))
      (19/64*x.y 30^2*x.z^2- 3/4*x.y 30*x.a*x.z- x.y 28+3*x.a^2) := by
  have w0 := (h.t4).sub ((h.v2).cross (h.w2) h.scale (by decide) (by decide))
  have w1 := (w0).sub (h.v4)
  apply (w1).adjust
  · linear_combination -h.source.lo4
  · ring
  ring

#print axioms Data.w4

theorem Data.v5 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 5 (V 3)
      (- 25/96*x.y 30*x.y 29*x.z- 1/4*x.y 30*x.b*x.z- 1/4*x.y 29*x.a+1/3*x.y 27*x.z+10*x.a*x.b)
      (0) := by
  have yy : Mark v μ δ I J 5 (Y 27) (x.y 27*x.z) (0) := h.tag 27
  have w0 := (yy).sub (((h.t2).mul (h.t3) h.scale (by decide) (by decide)).times h.two)
  have w1 := (w0).sub (((h.t2).mul (h.v3) h.scale (by decide) (by decide)).times h.two)
  have w2 := (w1).sub (((h.t3).mul (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w3 := (w2).sub (((h.v2).mul (h.w3) h.scale (by decide) (by decide)).times h.two)
  have w4 := (w3).sub (((h.v3).mul (h.w2) h.scale (by decide) (by decide)).times h.two)
  apply ((w4).divide h.three).adjust
  · linear_combination -h.source.eq5/3-2*h.source.lo5/3
  · ring
  ring

#print axioms Data.v5

theorem Data.t5 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 5 (T 7)
      (- 19/96*x.y 30*x.y 29*x.z+1/4*x.y 30*x.b*x.z+1/4*x.y 29*x.a+1/3*x.y 27*x.z- 2*x.a*x.b)
      (0) := by
  have yy : Mark v μ δ I J 5 (Y 27) (x.y 27*x.z) (0) := h.tag 27
  have w0 := (yy).add ((h.v2).mul (h.w3) h.scale (by decide) (by decide))
  have w1 := (w0).add ((h.v3).mul (h.w2) h.scale (by decide) (by decide))
  have w2 := (w1).sub (((h.t2).mul (h.t3) h.scale (by decide) (by decide)).times h.two)
  have w3 := (w2).sub (((h.t2).mul (h.v3) h.scale (by decide) (by decide)).times h.two)
  have w4 := (w3).sub (((h.t3).mul (h.v2) h.scale (by decide) (by decide)).times h.two)
  apply ((w4).divide h.three).adjust
  · linear_combination -h.source.eq5/3+h.source.lo5/3
  · ring
  ring

#print axioms Data.t5

theorem Data.v6 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 6 (V 2)
      (- 1/4*x.y 30*(μ*x.d)*x.z+10*x.a*(μ*x.d)- 2/3*(μ*x.f))
      (37/768*x.y 30^3*x.z^3+43/32*x.y 30^2*x.a*x.z^2- 1/6*x.y 30*x.y 28*x.z- 11/4*x.y 30*x.a^2*x.z
     - 4*x.y 28*x.a+1/3*x.y 26*x.z- 10/3*x.a^3) := by
  have yy : Mark v μ δ I J 6 (Y 26) (0) (x.y 26*x.z) := h.tag 26
  have w0 := (yy).sub ((h.l6).times h.two)
  have w1 := (w0).sub (((h.t2).cross (h.t2) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide))
  have w2 := (w1).sub (((h.t2).mul (h.t4) h.scale (by decide) (by decide)).times h.two)
  have w3 := (w2).sub (((h.t2).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w4 := (w3).sub (((h.t4).mul (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w5 := (w4).sub (((h.v2).mul (h.w4) h.scale (by decide) (by decide)).times h.two)
  have w6 := (w5).sub (((h.v4).mul (h.w2) h.scale (by decide) (by decide)).times h.two)
  apply ((w6).divide h.three).adjust
  · linear_combination -h.source.eq6/3-2*h.source.lo6/3
  · ring
  ring

#print axioms Data.v6

theorem Data.t6 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 6 (T 6)
      (1/4*x.y 30*(μ*x.d)*x.z- 2*x.a*(μ*x.d)+1/3*(μ*x.f))
      (125/1536*x.y 30^3*x.z^3- 25/64*x.y 30^2*x.a*x.z^2- 7/24*x.y 30*x.y 28*x.z+5/8*x.y 30*x.a^2*x.z
     +x.y 28*x.a+1/3*x.y 26*x.z- 1/3*x.a^3) := by
  have yy : Mark v μ δ I J 6 (Y 26) (0) (x.y 26*x.z) := h.tag 26
  have w0 := (yy).add (h.l6)
  have w1 := (w0).add ((h.v2).mul (h.w4) h.scale (by decide) (by decide))
  have w2 := (w1).add ((h.v4).mul (h.w2) h.scale (by decide) (by decide))
  have w3 := (w2).sub (((h.t2).cross (h.t2) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide))
  have w4 := (w3).sub (((h.t2).mul (h.t4) h.scale (by decide) (by decide)).times h.two)
  have w5 := (w4).sub (((h.t2).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w6 := (w5).sub (((h.t4).mul (h.v2) h.scale (by decide) (by decide)).times h.two)
  apply ((w6).divide h.three).adjust
  · linear_combination -h.source.eq6/3+h.source.lo6/3
  · ring
  ring

#print axioms Data.t6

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
theorem Data.v7 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 7 (V 1)
      (- 1/4*x.y 29*(μ*x.d)+10*x.b*(μ*x.d)- 2/3*(μ*x.g))
      (149/768*x.y 30^2*x.y 29*x.z^2+41/32*x.y 30^2*x.b*x.z^2+31/48*x.y 30*x.y 29*x.a*x.z
     - 1/4*x.y 30*x.y 27*x.z^2- 5/2*x.y 30*x.a*x.b*x.z- 1/6*x.y 29*x.y 28- 1/4*x.y 29*x.a^2
     - 4*x.y 28*x.b- 2/3*x.y 27*x.a*x.z+1/3*x.y 25- 30*x.a^2*x.b) := by
  have yy : Mark v μ δ I J 7 (Y 25) (0) (x.y 25) := h.tag 25
  have w0 := (yy).sub ((h.l7).times h.two)
  have w1 := (w0).sub (((h.t2).cross (h.t2) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((((h.t2).mul (h.t3) h.scale (by decide) (by decide)).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w3 := (w2).sub (((h.t2).cross (h.t5) h.scale (by decide) (by decide)).times h.two)
  have w4 := (w3).sub (((h.t2).cross (h.v5) h.scale (by decide) (by decide)).times h.two)
  have w5 := (w4).sub (((h.t3).mul (h.t4) h.scale (by decide) (by decide)).times h.two)
  have w6 := (w5).sub (((h.t3).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w7 := (w6).sub (((h.t4).mul (h.v3) h.scale (by decide) (by decide)).times h.two)
  have w8 := (w7).sub (((h.t5).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w9 := (w8).sub (((h.v3).mul (h.w4) h.scale (by decide) (by decide)).times h.two)
  have w10 := (w9).sub (((h.v4).mul (h.w3) h.scale (by decide) (by decide)).times h.two)
  have w11 := (w10).sub (((h.v5).cross (h.w2) h.scale (by decide) (by decide)).times h.two)
  apply ((w11).divide h.three).adjust
  · linear_combination -h.source.eq7/3-2*h.source.lo7/3
  · ring
  ring

#print axioms Data.v7

theorem Data.t7 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 7 (T 5)
      (1/4*x.y 29*(μ*x.d)- 2*x.b*(μ*x.d)+1/3*(μ*x.g))
      (299/1536*x.y 30^2*x.y 29*x.z^2- 21/64*x.y 30^2*x.b*x.z^2- 31/96*x.y 30*x.y 29*x.a*x.z
     - 5/24*x.y 30*x.y 27*x.z^2+1/4*x.y 30*x.a*x.b*x.z- 7/24*x.y 29*x.y 28+1/8*x.y 29*x.a^2+x.y 28*x.b
     +1/3*x.y 27*x.a*x.z+1/3*x.y 25+3*x.a^2*x.b) := by
  have yy : Mark v μ δ I J 7 (Y 25) (0) (x.y 25) := h.tag 25
  have w0 := (yy).add (h.l7)
  have w1 := (w0).add ((h.v3).mul (h.w4) h.scale (by decide) (by decide))
  have w2 := (w1).add ((h.v4).mul (h.w3) h.scale (by decide) (by decide))
  have w3 := (w2).add ((h.v5).cross (h.w2) h.scale (by decide) (by decide))
  have w4 := (w3).sub (((h.t2).cross (h.t2) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((((h.t2).mul (h.t3) h.scale (by decide) (by decide)).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w6 := (w5).sub (((h.t2).cross (h.t5) h.scale (by decide) (by decide)).times h.two)
  have w7 := (w6).sub (((h.t2).cross (h.v5) h.scale (by decide) (by decide)).times h.two)
  have w8 := (w7).sub (((h.t3).mul (h.t4) h.scale (by decide) (by decide)).times h.two)
  have w9 := (w8).sub (((h.t3).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w10 := (w9).sub (((h.t4).mul (h.v3) h.scale (by decide) (by decide)).times h.two)
  have w11 := (w10).sub (((h.t5).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  apply ((w11).divide h.three).adjust
  · linear_combination -h.source.eq7/3+h.source.lo7/3
  · ring
  ring

#print axioms Data.t7

theorem Data.v8 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 8 (V 0)
      (3*(μ*x.d)^2)
      (5/8*x.y 30^2*(μ*x.d)*x.z^2- 2*x.y 30*x.a*(μ*x.d)*x.z+1/12*x.y 30*(μ*x.f)*x.z- 2*x.y 28*(μ*x.d)
     - 24*x.a^2*(μ*x.d)+2*x.a*(μ*x.f)) := by
  have yy : Mark v μ δ I J 8 (Y 24) (0) (0) := h.tag 24
  have w0 := (yy).sub (((h.t2).cross (h.t2) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((((h.t2).mul (h.t4) h.scale (by decide) (by decide)).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w2 := (w1).sub (((h.t2).cross (h.t6) h.scale (by decide) (by decide)).times h.two)
  have w3 := (w2).sub (((h.t2).cross (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w4 := (w3).sub ((h.t4).mul (h.t4) h.scale (by decide) (by decide))
  have w5 := (w4).sub (((h.t4).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w6 := (w5).sub (((h.t6).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  apply (w6).adjust
  · linear_combination -h.source.eq8
  · ring
  ring

#print axioms Data.v8

theorem Data.l8 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 8 (L 4)
      (3*(μ*x.d)^2)
      (63/64*x.y 30^2*(μ*x.d)*x.z^2- 3/4*x.y 30*x.a*(μ*x.d)*x.z- 3*x.y 28*(μ*x.d)- 9*x.a^2*(μ*x.d)) := by
  have w0 := (((h.v4).mul (h.w4) h.scale (by decide) (by decide)).times (show v (-1)=1 by rw [v.map_neg,map_one])).sub ((h.v6).cross (h.w2) h.scale (by decide) (by decide))
  have w1 := (w0).sub (h.v8)
  apply (w1).adjust
  · linear_combination -h.source.lo8
  · ring
  ring

#print axioms Data.l8

theorem Data.t9 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 9 (T 3)
      (1/32*x.y 30*x.y 29*(μ*x.d)*x.z- 1/4*x.y 30*x.b*(μ*x.d)*x.z+1/24*x.y 30*(μ*x.g)*x.z
     - 1/4*x.y 29*x.a*(μ*x.d)+1/24*x.y 29*(μ*x.f)- 30*x.a*x.b*(μ*x.d)+x.a*(μ*x.g)+x.b*(μ*x.f)
     - 1/2*(μ*x.e))
      (- 1507/6144*x.y 30^3*x.y 29*x.z^3- 11/256*x.y 30^3*x.b*x.z^3- 67/768*x.y 30^2*x.y 29*x.a*x.z^2
     +107/384*x.y 30^2*x.y 27*x.z^3- 107/32*x.y 30^2*x.a*x.b*x.z^2+35/64*x.y 30*x.y 29*x.y 28*x.z
     - 11/32*x.y 30*x.y 29*x.a^2*x.z+1/8*x.y 30*x.y 28*x.b*x.z+1/24*x.y 30*x.y 27*x.a*x.z^2
     - 1/3*x.y 30*x.y 25*x.z+39/4*x.y 30*x.a^2*x.b*x.z+1/8*x.y 29*x.y 28*x.a- 1/3*x.y 29*x.y 26*x.z
     +7/12*x.y 29*x.a^3- 1/3*x.y 28*x.y 27*x.z+11*x.y 28*x.a*x.b+1/2*x.y 27*x.a^2*x.z+1/2*x.y 23*x.z
     +30*x.a^3*x.b) := by
  have yy : Mark v μ δ I J 9 (Y 23) (0) (x.y 23*x.z) := h.tag 23
  have w0 := (yy).sub (h.p9)
  have w1 := (w0).sub (((h.t2).cross (h.t2) h.scale (by decide) (by decide)).mul (h.v5) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((((h.t2).mul (h.t3) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w3 := (w2).sub ((((h.t2).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).times h.two)
  have w4 := (w3).sub ((((h.t2).cross (h.t5) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w5 := (w4).sub (((h.t2).mul (h.t7) h.scale (by decide) (by decide)).times h.two)
  have w6 := (w5).sub (((h.t2).mul (h.v7) h.scale (by decide) (by decide)).times h.two)
  have w7 := (w6).sub ((((h.t3).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w8 := (w7).sub (((h.t3).mul (h.t6) h.scale (by decide) (by decide)).times h.two)
  have w9 := (w8).sub (((h.t3).mul (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w10 := (w9).sub (((h.t4).mul (h.t5) h.scale (by decide) (by decide)).times h.two)
  have w11 := (w10).sub (((h.t4).mul (h.v5) h.scale (by decide) (by decide)).times h.two)
  have w12 := (w11).sub (((h.t5).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w13 := (w12).sub (((h.t6).mul (h.v3) h.scale (by decide) (by decide)).times h.two)
  have w14 := (w13).sub (((h.t7).mul (h.v2) h.scale (by decide) (by decide)).times h.two)
  apply ((w14).divide h.two).adjust
  · linear_combination -h.source.eq9/2
  · ring
  ring

#print axioms Data.t9

theorem Data.l9 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 9 (L 3)
      (7/8*x.y 30*x.y 29*(μ*x.d)*x.z+1/8*x.y 30*(μ*x.g)*x.z+1/8*x.y 29*(μ*x.f)- x.y 27*(μ*x.d)*x.z
     - 120*x.a*x.b*(μ*x.d)+3*x.a*(μ*x.g)+3*x.b*(μ*x.f)- 1/2*(μ*x.e))
      (- 203/1024*x.y 30^3*x.y 29*x.z^3- 35/128*x.y 30^3*x.b*x.z^3- 133/128*x.y 30^2*x.y 29*x.a*x.z^2
     +27/128*x.y 30^2*x.y 27*x.z^3- 225/16*x.y 30^2*x.a*x.b*x.z^2+21/64*x.y 30*x.y 29*x.y 28*x.z
     - 21/16*x.y 30*x.y 29*x.a^2*x.z+7/8*x.y 30*x.y 28*x.b*x.z+9/8*x.y 30*x.y 27*x.a*x.z^2
     - 3/8*x.y 30*x.y 25*x.z+75/2*x.y 30*x.a^2*x.b*x.z+7/8*x.y 29*x.y 28*x.a- 3/8*x.y 29*x.y 26*x.z
     +5/2*x.y 29*x.a^3+45*x.y 28*x.a*x.b+3/2*x.y 27*x.a^2*x.z- x.y 26*x.b*x.z- x.y 25*x.a
     +1/2*x.y 23*x.z+100*x.a^3*x.b) := by
  have w0 := (h.t9).sub ((h.v5).mul (h.w4) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((h.v6).mul (h.w3) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((h.v7).mul (h.w2) h.scale (by decide) (by decide))
  apply (w2).adjust
  · linear_combination -h.source.lo9
  · ring
  ring

#print axioms Data.l9

theorem Data.t10 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 10 (T 2)
      (- 12*x.a*(μ*x.d)^2+(μ*x.d)*(μ*x.f))
      (- 1/512*x.y 30^3*(μ*x.d)*x.z^3- 153/64*x.y 30^2*x.a*(μ*x.d)*x.z^2+3/32*x.y 30^2*(μ*x.f)*x.z^2
     +69/8*x.y 30*x.a^2*(μ*x.d)*x.z- 1/2*x.y 30*x.a*(μ*x.f)*x.z+8*x.y 28*x.a*(μ*x.d)
     - 1/3*x.y 28*(μ*x.f)+21*x.a^3*(μ*x.d)- 2*x.a^2*(μ*x.f)) := by
  have yy : Mark v μ δ I J 10 (Y 22) (0) (0) := h.tag 22
  have w0 := (yy).sub (h.p10)
  have w1 := (w0).sub (((h.t2).cross (h.t2) h.scale (by decide) (by decide)).mul (h.v6) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((((h.t2).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w3 := (w2).sub ((((h.t2).cross (h.t6) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w4 := (w3).sub (((h.t2).mul (h.v8) h.scale (by decide) (by decide)).times h.two)
  have w5 := (w4).sub (((h.t4).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide))
  have w6 := (w5).sub (((h.t4).mul (h.t6) h.scale (by decide) (by decide)).times h.two)
  have w7 := (w6).sub (((h.t4).mul (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w8 := (w7).sub (((h.t6).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  apply ((w8).divide h.two).adjust
  · linear_combination -h.source.eq10/2
  · ring
  ring

#print axioms Data.t10

theorem Data.l10 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 10 (L 2)
      (3/8*x.y 30*(μ*x.d)^2*x.z- 51*x.a*(μ*x.d)^2+3*(μ*x.d)*(μ*x.f))
      (- 77/512*x.y 30^3*(μ*x.d)*x.z^3- 717/64*x.y 30^2*x.a*(μ*x.d)*x.z^2+9/32*x.y 30^2*(μ*x.f)*x.z^2
     +1/2*x.y 30*x.y 28*(μ*x.d)*x.z+273/8*x.y 30*x.a^2*(μ*x.d)*x.z- 3/2*x.y 30*x.a*(μ*x.f)*x.z
     +36*x.y 28*x.a*(μ*x.d)- x.y 28*(μ*x.f)- x.y 26*(μ*x.d)*x.z+73*x.a^3*(μ*x.d)- 6*x.a^2*(μ*x.f)) := by
  have w0 := (h.t10).sub ((h.v6).mul (h.w4) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((h.v8).mul (h.w2) h.scale (by decide) (by decide))
  apply (w1).adjust
  · linear_combination -h.source.lo10
  · ring
  ring

#print axioms Data.l10

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
