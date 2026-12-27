import SecondPoleLinkPeakExtraOcticShape

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 7300000
set_option maxRecDepth 38000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}
variable [chK : CharZero K]
include chK
theorem Data.p11 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 11 (P 9)
      (0)
      (1/4*x.y 30*(μ*x.e)*x.z- 2*x.a*(μ*x.e)) := by

  apply ((h.p9).cross (h.v2) h.scale (by decide) (by decide)).adjust
  · linear_combination h.source.p11
  · ring
  ring

#print axioms Data.p11

theorem Data.t11 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 11 (T 1)
      (- 12*x.b*(μ*x.d)^2+(μ*x.d)*(μ*x.g))
      (- 1/512*x.y 30^2*x.y 29*(μ*x.d)*x.z^2- 155/64*x.y 30^2*x.b*(μ*x.d)*x.z^2+19/192*x.y 30^2*(μ*x.g)*x.z^2
     +1/32*x.y 30*x.y 29*x.a*(μ*x.d)*x.z- 1/192*x.y 30*x.y 29*(μ*x.f)*x.z
     +27/4*x.y 30*x.a*x.b*(μ*x.d)*x.z- 1/4*x.y 30*x.a*(μ*x.g)*x.z- 1/8*x.y 30*x.b*(μ*x.f)*x.z
     +15/8*x.y 29*x.a^2*(μ*x.d)- 1/8*x.y 29*x.a*(μ*x.f)+8*x.y 28*x.b*(μ*x.d)- 1/3*x.y 28*(μ*x.g)
     +21*x.a^2*x.b*(μ*x.d)+x.a^2*(μ*x.g)- 3*x.a*x.b*(μ*x.f)) := by
  have yy : Mark v μ δ I J 11 (Y 21) (0) (0) := h.tag 21
  have w0 := (yy).sub (h.p11)
  have w1 := (w0).sub ((h.p9).cross (h.t2) h.scale (by decide) (by decide))
  have w2 := (w1).sub (((h.t2).cross (h.t2) h.scale (by decide) (by decide)).mul (h.v7) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((((h.t2).mul (h.t3) h.scale (by decide) (by decide)).cross (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w4 := (w3).sub ((((h.t2).mul (h.t4) h.scale (by decide) (by decide)).cross (h.v5) h.scale (by decide) (by decide)).times h.two)
  have w5 := (w4).sub ((((h.t2).cross (h.t5) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w6 := (w5).sub ((((h.t2).cross (h.t6) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).times h.two)
  have w7 := (w6).sub ((((h.t2).mul (h.t7) h.scale (by decide) (by decide)).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w8 := (w7).sub (((h.t2).cross (h.t9) h.scale (by decide) (by decide)).times h.two)
  have w9 := (w8).sub ((((h.t3).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w10 := (w9).sub ((((h.t3).mul (h.t6) h.scale (by decide) (by decide)).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w11 := (w10).sub (((h.t3).mul (h.v8) h.scale (by decide) (by decide)).times h.two)
  have w12 := (w11).sub (((h.t4).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide))
  have w13 := (w12).sub ((((h.t4).mul (h.t5) h.scale (by decide) (by decide)).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w14 := (w13).sub (((h.t4).mul (h.t7) h.scale (by decide) (by decide)).times h.two)
  have w15 := (w14).sub (((h.t4).mul (h.v7) h.scale (by decide) (by decide)).times h.two)
  have w16 := (w15).sub (((h.t5).cross (h.t6) h.scale (by decide) (by decide)).times h.two)
  have w17 := (w16).sub (((h.t5).cross (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w18 := (w17).sub (((h.t6).cross (h.v5) h.scale (by decide) (by decide)).times h.two)
  have w19 := (w18).sub (((h.t7).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w20 := (w19).sub (((h.t9).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  apply ((w20).divide h.two).adjust
  · linear_combination -h.source.eq11/2
  · ring
  ring

#print axioms Data.t11

theorem Data.l11 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 11 (L 1)
      (3/8*x.y 29*(μ*x.d)^2- 51*x.b*(μ*x.d)^2+3*(μ*x.d)*(μ*x.g))
      (- 301/512*x.y 30^2*x.y 29*(μ*x.d)*x.z^2- 711/64*x.y 30^2*x.b*(μ*x.d)*x.z^2
     +19/64*x.y 30^2*(μ*x.g)*x.z^2- 59/32*x.y 30*x.y 29*x.a*(μ*x.d)*x.z
     - 1/64*x.y 30*x.y 29*(μ*x.f)*x.z+3/4*x.y 30*x.y 27*(μ*x.d)*x.z^2+111/4*x.y 30*x.a*x.b*(μ*x.d)*x.z
     - 3/4*x.y 30*x.a*(μ*x.g)*x.z- 3/8*x.y 30*x.b*(μ*x.f)*x.z+1/2*x.y 29*x.y 28*(μ*x.d)
     +51/8*x.y 29*x.a^2*(μ*x.d)- 3/8*x.y 29*x.a*(μ*x.f)+36*x.y 28*x.b*(μ*x.d)- x.y 28*(μ*x.g)
     +2*x.y 27*x.a*(μ*x.d)*x.z- x.y 25*(μ*x.d)+153*x.a^2*x.b*(μ*x.d)+3*x.a^2*(μ*x.g)
     - 9*x.a*x.b*(μ*x.f)) := by
  have w0 := (h.t11).sub ((h.v7).mul (h.w4) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((h.v8).mul (h.w3) h.scale (by decide) (by decide))
  apply (w1).adjust
  · linear_combination -h.source.lo11
  · ring
  ring

#print axioms Data.l11

theorem Data.p12 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 12 (P 8)
      (- 4*(μ*x.d)^3)
      (- 27/32*x.y 30^2*(μ*x.d)^2*x.z^2+9/2*x.y 30*x.a*(μ*x.d)^2*x.z- 1/4*x.y 30*(μ*x.d)*(μ*x.f)*x.z
     +3*x.y 28*(μ*x.d)^2+18*x.a^2*(μ*x.d)^2- 6*x.a*(μ*x.d)*(μ*x.f)+1/3*(μ*x.f)^2) := by
  have yy : Mark v μ δ I J 12 (Y 20) (0) (0) := h.tag 20
  have w0 := (yy).sub ((h.p10).cross (h.t2) h.scale (by decide) (by decide))
  have w1 := (w0).sub (((h.t10).cross (h.t2) h.scale (by decide) (by decide)).times h.two)
  have w2 := (w1).sub (((h.t10).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w3 := (w2).sub (((h.t2).cross (h.t2) h.scale (by decide) (by decide)).mul (h.v8) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((((h.t2).mul (h.t4) h.scale (by decide) (by decide)).cross (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w5 := (w4).sub ((((h.t2).cross (h.t6) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w6 := (w5).sub (((h.t4).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide))
  have w7 := (w6).sub ((((h.t4).mul (h.t6) h.scale (by decide) (by decide)).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w8 := (w7).sub (((h.t4).mul (h.v8) h.scale (by decide) (by decide)).times h.two)
  have w9 := (w8).sub ((h.t6).cross (h.t6) h.scale (by decide) (by decide))
  have w10 := (w9).sub (((h.t6).cross (h.v6) h.scale (by decide) (by decide)).times h.two)
  apply (w10).adjust
  · linear_combination -h.source.eq12
  · ring
  ring

#print axioms Data.p12

theorem Data.p13 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 13 (P 7)
      (7/8*x.y 30*x.y 29*(μ*x.d)^2*x.z- x.y 27*(μ*x.d)^2*x.z- 120*x.a*x.b*(μ*x.d)^2- 2*(μ*x.d)*(μ*x.e)
     +2/3*(μ*x.f)*(μ*x.g))
      (- 203/512*x.y 30^3*x.y 29*(μ*x.d)*x.z^3- 35/64*x.y 30^3*x.b*(μ*x.d)*x.z^3
     - 133/64*x.y 30^2*x.y 29*x.a*(μ*x.d)*x.z^2+27/64*x.y 30^2*x.y 27*(μ*x.d)*x.z^3
     - 225/8*x.y 30^2*x.a*x.b*(μ*x.d)*x.z^2- 21/64*x.y 30^2*(μ*x.e)*x.z^2
     +21/32*x.y 30*x.y 29*x.y 28*(μ*x.d)*x.z- 21/8*x.y 30*x.y 29*x.a^2*(μ*x.d)*x.z
     +7/4*x.y 30*x.y 28*x.b*(μ*x.d)*x.z+9/4*x.y 30*x.y 27*x.a*(μ*x.d)*x.z^2
     - 3/4*x.y 30*x.y 25*(μ*x.d)*x.z+75*x.y 30*x.a^2*x.b*(μ*x.d)*x.z+1/4*x.y 30*x.a*(μ*x.e)*x.z
     +7/4*x.y 29*x.y 28*x.a*(μ*x.d)- 3/4*x.y 29*x.y 26*(μ*x.d)*x.z+5*x.y 29*x.a^3*(μ*x.d)
     +90*x.y 28*x.a*x.b*(μ*x.d)+x.y 28*(μ*x.e)+3*x.y 27*x.a^2*(μ*x.d)*x.z- 2*x.y 26*x.b*(μ*x.d)*x.z
     - 2*x.y 25*x.a*(μ*x.d)+x.y 23*(μ*x.d)*x.z+200*x.a^3*x.b*(μ*x.d)+3*x.a^2*(μ*x.e)) := by
  have yy : Mark v μ δ I J 13 (Y 19) (0) (0) := h.tag 19
  have w0 := (yy).sub ((h.p10).mul (h.t3) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((h.p11).mul (h.t2) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((h.p9).mul (h.t4) h.scale (by decide) (by decide))
  have w3 := (w2).sub (((h.t10).mul (h.t3) h.scale (by decide) (by decide)).times h.two)
  have w4 := (w3).sub (((h.t10).mul (h.v3) h.scale (by decide) (by decide)).times h.two)
  have w5 := (w4).sub (((h.t11).mul (h.t2) h.scale (by decide) (by decide)).times h.two)
  have w6 := (w5).sub (((h.t11).mul (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w7 := (w6).sub ((((h.t2).mul (h.t3) h.scale (by decide) (by decide)).mul (h.v8) h.scale (by decide) (by decide)).times h.two)
  have w8 := (w7).sub ((((h.t2).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v7) h.scale (by decide) (by decide)).times h.two)
  have w9 := (w8).sub ((((h.t2).cross (h.t5) h.scale (by decide) (by decide)).mul (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w10 := (w9).sub ((((h.t2).cross (h.t6) h.scale (by decide) (by decide)).mul (h.v5) h.scale (by decide) (by decide)).times h.two)
  have w11 := (w10).sub ((((h.t2).mul (h.t7) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w12 := (w11).sub ((((h.t2).cross (h.t9) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w13 := (w12).sub ((((h.t3).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w14 := (w13).sub ((((h.t3).mul (h.t6) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w15 := (w14).sub (((h.t4).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v5) h.scale (by decide) (by decide))
  have w16 := (w15).sub ((((h.t4).mul (h.t5) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w17 := (w16).sub ((((h.t4).mul (h.t6) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).times h.two)
  have w18 := (w17).sub ((((h.t4).mul (h.t7) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w19 := (w18).sub (((h.t4).mul (h.t9) h.scale (by decide) (by decide)).times h.two)
  have w20 := (w19).sub ((((h.t5).cross (h.t6) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w21 := (w20).sub (((h.t5).mul (h.v8) h.scale (by decide) (by decide)).times h.two)
  have w22 := (w21).sub (((h.t6).mul (h.t7) h.scale (by decide) (by decide)).times h.two)
  have w23 := (w22).sub (((h.t6).mul (h.v7) h.scale (by decide) (by decide)).times h.two)
  have w24 := (w23).sub (((h.t7).mul (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w25 := (w24).sub (((h.t9).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  apply (w25).adjust
  · linear_combination -h.source.eq13
  · ring
  ring

#print axioms Data.p13

theorem Data.p14 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 14 (P 6)
      (- x.y 30*(μ*x.d)^3*x.z- 32*x.a*(μ*x.d)^3+2*(μ*x.d)^2*(μ*x.f))
      (- 31/64*x.y 30^3*(μ*x.d)^2*x.z^3- 45/4*x.y 30^2*x.a*(μ*x.d)^2*x.z^2
     +19/32*x.y 30^2*(μ*x.d)*(μ*x.f)*x.z^2+13/8*x.y 30*x.y 28*(μ*x.d)^2*x.z
     +33*x.y 30*x.a^2*(μ*x.d)^2*x.z- 3/2*x.y 30*x.a*(μ*x.d)*(μ*x.f)*x.z- 1/24*x.y 30*(μ*x.f)^2*x.z
     +39*x.y 28*x.a*(μ*x.d)^2- 2*x.y 28*(μ*x.d)*(μ*x.f)- x.y 26*(μ*x.d)^2*x.z+64*x.a^3*(μ*x.d)^2
     +6*x.a^2*(μ*x.d)*(μ*x.f)- x.a*(μ*x.f)^2) := by
  have yy : Mark v μ δ I J 14 (Y 18) (0) (0) := h.tag 18
  have w0 := (yy).sub ((h.p10).mul (h.t4) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((h.p12).mul (h.t2) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((((h.t10).cross (h.t2) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w3 := (w2).sub (((h.t10).mul (h.t4) h.scale (by decide) (by decide)).times h.two)
  have w4 := (w3).sub (((h.t10).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w5 := (w4).sub ((((h.t2).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v8) h.scale (by decide) (by decide)).times h.two)
  have w6 := (w5).sub ((((h.t2).cross (h.t6) h.scale (by decide) (by decide)).mul (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w7 := (w6).sub (((h.t4).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v6) h.scale (by decide) (by decide))
  have w8 := (w7).sub ((((h.t4).mul (h.t6) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w9 := (w8).sub (((h.t6).cross (h.t6) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide))
  have w10 := (w9).sub (((h.t6).mul (h.v8) h.scale (by decide) (by decide)).times h.two)
  apply (w10).adjust
  · linear_combination -h.source.eq14
  · ring
  ring

#print axioms Data.p14

theorem Data.p15 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 15 (P 5)
      (- x.y 29*(μ*x.d)^3- 32*x.b*(μ*x.d)^3+2*(μ*x.d)^2*(μ*x.g))
      (- 13/16*x.y 30^2*x.y 29*(μ*x.d)^2*x.z^2- 99/8*x.y 30^2*x.b*(μ*x.d)^2*x.z^2
     +21/32*x.y 30^2*(μ*x.d)*(μ*x.g)*x.z^2- 5*x.y 30*x.y 29*x.a*(μ*x.d)^2*x.z
     +25/48*x.y 30*x.y 29*(μ*x.d)*(μ*x.f)*x.z+5/8*x.y 30*x.y 27*(μ*x.d)^2*x.z^2
     +6*x.y 30*x.a*x.b*(μ*x.d)^2*x.z- 1/2*x.y 30*x.a*(μ*x.d)*(μ*x.g)*x.z
     +1/2*x.y 30*x.b*(μ*x.d)*(μ*x.f)*x.z- 1/4*x.y 30*(μ*x.d)*(μ*x.e)*x.z+13/8*x.y 29*x.y 28*(μ*x.d)^2
     +12*x.y 29*x.a^2*(μ*x.d)^2- 3/2*x.y 29*x.a*(μ*x.d)*(μ*x.f)+1/24*x.y 29*(μ*x.f)^2
     +39*x.y 28*x.b*(μ*x.d)^2- 2*x.y 28*(μ*x.d)*(μ*x.g)+7*x.y 27*x.a*(μ*x.d)^2*x.z
     - 2/3*x.y 27*(μ*x.d)*(μ*x.f)*x.z- x.y 25*(μ*x.d)^2+744*x.a^2*x.b*(μ*x.d)^2
     - 6*x.a^2*(μ*x.d)*(μ*x.g)- 68*x.a*x.b*(μ*x.d)*(μ*x.f)+10*x.a*(μ*x.d)*(μ*x.e)+x.b*(μ*x.f)^2
     - 2/3*(μ*x.e)*(μ*x.f)) := by
  have yy : Mark v μ δ I J 15 (Y 17) (0) (0) := h.tag 17
  have w0 := (yy).sub ((h.p10).cross (h.t5) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((h.p11).mul (h.t4) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((h.p12).mul (h.t3) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((h.p13).cross (h.t2) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((h.p9).cross (h.t6) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((((h.t10).cross (h.t2) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).times h.two)
  have w6 := (w5).sub ((((h.t10).mul (h.t3) h.scale (by decide) (by decide)).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w7 := (w6).sub (((h.t10).cross (h.t5) h.scale (by decide) (by decide)).times h.two)
  have w8 := (w7).sub (((h.t10).cross (h.v5) h.scale (by decide) (by decide)).times h.two)
  have w9 := (w8).sub ((((h.t11).mul (h.t2) h.scale (by decide) (by decide)).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w10 := (w9).sub (((h.t11).mul (h.t4) h.scale (by decide) (by decide)).times h.two)
  have w11 := (w10).sub (((h.t11).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w12 := (w11).sub ((((h.t2).cross (h.t5) h.scale (by decide) (by decide)).mul (h.v8) h.scale (by decide) (by decide)).times h.two)
  have w13 := (w12).sub ((((h.t2).cross (h.t6) h.scale (by decide) (by decide)).mul (h.v7) h.scale (by decide) (by decide)).times h.two)
  have w14 := (w13).sub ((((h.t2).mul (h.t7) h.scale (by decide) (by decide)).cross (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w15 := (w14).sub ((((h.t2).cross (h.t9) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w16 := (w15).sub ((((h.t3).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v8) h.scale (by decide) (by decide)).times h.two)
  have w17 := (w16).sub ((((h.t3).mul (h.t6) h.scale (by decide) (by decide)).cross (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w18 := (w17).sub (((h.t4).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v7) h.scale (by decide) (by decide))
  have w19 := (w18).sub ((((h.t4).mul (h.t5) h.scale (by decide) (by decide)).cross (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w20 := (w19).sub ((((h.t4).mul (h.t6) h.scale (by decide) (by decide)).cross (h.v5) h.scale (by decide) (by decide)).times h.two)
  have w21 := (w20).sub ((((h.t4).mul (h.t7) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w22 := (w21).sub ((((h.t4).mul (h.t9) h.scale (by decide) (by decide)).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w23 := (w22).sub ((((h.t5).cross (h.t6) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w24 := (w23).sub (((h.t6).cross (h.t6) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide))
  have w25 := (w24).sub ((((h.t6).mul (h.t7) h.scale (by decide) (by decide)).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w26 := (w25).sub (((h.t6).cross (h.t9) h.scale (by decide) (by decide)).times h.two)
  have w27 := (w26).sub (((h.t7).mul (h.v8) h.scale (by decide) (by decide)).times h.two)
  have w28 := (w27).sub (((h.t9).cross (h.v6) h.scale (by decide) (by decide)).times h.two)
  apply (w28).adjust
  · linear_combination -h.source.eq15
  · ring
  ring

#print axioms Data.p15

theorem Data.p16 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 16 (P 4)
      ((μ*x.d)^4)
      (9/32*x.y 30^2*(μ*x.d)^3*x.z^2- 13/2*x.y 30*x.a*(μ*x.d)^3*x.z+1/2*x.y 30*(μ*x.d)^2*(μ*x.f)*x.z
     - x.y 28*(μ*x.d)^3+194*x.a^2*(μ*x.d)^3- 28*x.a*(μ*x.d)^2*(μ*x.f)+(μ*x.d)*(μ*x.f)^2) := by
  have yy : Mark v μ δ I J 16 (Y 16) (0) (0) := h.tag 16
  have w0 := (yy).sub ((h.p10).cross (h.t6) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((h.p12).mul (h.t4) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((h.p14).cross (h.t2) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((((h.t10).cross (h.t2) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w4 := (w3).sub ((((h.t10).mul (h.t4) h.scale (by decide) (by decide)).cross (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w5 := (w4).sub (((h.t10).cross (h.t6) h.scale (by decide) (by decide)).times h.two)
  have w6 := (w5).sub (((h.t10).cross (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w7 := (w6).sub ((((h.t2).cross (h.t6) h.scale (by decide) (by decide)).mul (h.v8) h.scale (by decide) (by decide)).times h.two)
  have w8 := (w7).sub (((h.t4).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v8) h.scale (by decide) (by decide))
  have w9 := (w8).sub ((((h.t4).mul (h.t6) h.scale (by decide) (by decide)).cross (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w10 := (w9).sub (((h.t6).cross (h.t6) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide))
  apply (w10).adjust
  · linear_combination -h.source.eq16
  · ring
  ring

#print axioms Data.p16

theorem Data.p17 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 17 (P 3)
      (- 5/12*x.y 30*x.y 29*(μ*x.d)^3*x.z- 4*x.y 30*x.b*(μ*x.d)^3*x.z+1/4*x.y 30*(μ*x.d)^2*(μ*x.g)*x.z
     - 4*x.y 29*x.a*(μ*x.d)^3+1/4*x.y 29*(μ*x.d)^2*(μ*x.f)+1/3*x.y 27*(μ*x.d)^3*x.z
     +560*x.a*x.b*(μ*x.d)^3- 34*x.a*(μ*x.d)^2*(μ*x.g)- 34*x.b*(μ*x.d)^2*(μ*x.f)+3*(μ*x.d)^2*(μ*x.e)
     +2*(μ*x.d)*(μ*x.f)*(μ*x.g))
      (925/1024*x.y 30^3*x.y 29*(μ*x.d)^2*x.z^3+117/128*x.y 30^3*x.b*(μ*x.d)^2*x.z^3
     - 77/768*x.y 30^3*(μ*x.d)*(μ*x.g)*x.z^3+695/128*x.y 30^2*x.y 29*x.a*(μ*x.d)^2*x.z^2
     - 307/768*x.y 30^2*x.y 29*(μ*x.d)*(μ*x.f)*x.z^2- 67/64*x.y 30^2*x.y 27*(μ*x.d)^2*x.z^3
     +3027/16*x.y 30^2*x.a*x.b*(μ*x.d)^2*x.z^2- 239/32*x.y 30^2*x.a*(μ*x.d)*(μ*x.g)*x.z^2
     - 235/32*x.y 30^2*x.b*(μ*x.d)*(μ*x.f)*x.z^2+5/8*x.y 30^2*(μ*x.d)*(μ*x.e)*x.z^2
     +3/16*x.y 30^2*(μ*x.f)*(μ*x.g)*x.z^2- 15/8*x.y 30*x.y 29*x.y 28*(μ*x.d)^2*x.z
     +347/16*x.y 30*x.y 29*x.a^2*(μ*x.d)^2*x.z- 65/48*x.y 30*x.y 29*x.a*(μ*x.d)*(μ*x.f)*x.z
     - 1/96*x.y 30*x.y 29*(μ*x.f)^2*x.z- 3*x.y 30*x.y 28*x.b*(μ*x.d)^2*x.z
     +1/3*x.y 30*x.y 28*(μ*x.d)*(μ*x.g)*x.z- 29/4*x.y 30*x.y 27*x.a*(μ*x.d)^2*x.z^2
     +1/2*x.y 30*x.y 27*(μ*x.d)*(μ*x.f)*x.z^2+11/8*x.y 30*x.y 25*(μ*x.d)^2*x.z
     - 1029/2*x.y 30*x.a^2*x.b*(μ*x.d)^2*x.z+91/4*x.y 30*x.a^2*(μ*x.d)*(μ*x.g)*x.z
     +55/2*x.y 30*x.a*x.b*(μ*x.d)*(μ*x.f)*x.z- 2*x.y 30*x.a*(μ*x.d)*(μ*x.e)*x.z
     - x.y 30*x.a*(μ*x.f)*(μ*x.g)*x.z- 1/4*x.y 30*x.b*(μ*x.f)^2*x.z+1/12*x.y 30*(μ*x.e)*(μ*x.f)*x.z
     - 3*x.y 29*x.y 28*x.a*(μ*x.d)^2+1/3*x.y 29*x.y 28*(μ*x.d)*(μ*x.f)
     +11/8*x.y 29*x.y 26*(μ*x.d)^2*x.z- 79/2*x.y 29*x.a^3*(μ*x.d)^2+23/4*x.y 29*x.a^2*(μ*x.d)*(μ*x.f)
     - 1/4*x.y 29*x.a*(μ*x.f)^2+x.y 28*x.y 27*(μ*x.d)^2*x.z- 600*x.y 28*x.a*x.b*(μ*x.d)^2
     +24*x.y 28*x.a*(μ*x.d)*(μ*x.g)+24*x.y 28*x.b*(μ*x.d)*(μ*x.f)- 2*x.y 28*(μ*x.d)*(μ*x.e)
     - 2/3*x.y 28*(μ*x.f)*(μ*x.g)- 19*x.y 27*x.a^2*(μ*x.d)^2*x.z+4/3*x.y 27*x.a*(μ*x.d)*(μ*x.f)*x.z
     +9*x.y 26*x.b*(μ*x.d)^2*x.z- 2/3*x.y 26*(μ*x.d)*(μ*x.g)*x.z+9*x.y 25*x.a*(μ*x.d)^2
     - 2/3*x.y 25*(μ*x.d)*(μ*x.f)- 2*x.y 23*(μ*x.d)^2*x.z- 2700*x.a^3*x.b*(μ*x.d)^2
     +146/3*x.a^3*(μ*x.d)*(μ*x.g)+282*x.a^2*x.b*(μ*x.d)*(μ*x.f)- 24*x.a^2*(μ*x.d)*(μ*x.e)
     - 4*x.a^2*(μ*x.f)*(μ*x.g)- 6*x.a*x.b*(μ*x.f)^2+2*x.a*(μ*x.e)*(μ*x.f)) := by
  have yy : Mark v μ δ I J 17 (Y 15) (0) (0) := h.tag 15
  have w0 := (yy).sub ((h.p10).mul (h.t7) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((h.p11).mul (h.t6) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((h.p12).mul (h.t5) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((h.p13).mul (h.t4) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((h.p14).mul (h.t3) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((h.p15).mul (h.t2) h.scale (by decide) (by decide))
  have w6 := (w5).sub ((((h.t10).cross (h.t2) h.scale (by decide) (by decide)).mul (h.v5) h.scale (by decide) (by decide)).times h.two)
  have w7 := (w6).sub ((((h.t10).mul (h.t3) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w8 := (w7).sub ((((h.t10).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).times h.two)
  have w9 := (w8).sub ((((h.t10).cross (h.t5) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w10 := (w9).sub (((h.t10).mul (h.t7) h.scale (by decide) (by decide)).times h.two)
  have w11 := (w10).sub (((h.t10).mul (h.v7) h.scale (by decide) (by decide)).times h.two)
  have w12 := (w11).sub ((((h.t11).mul (h.t2) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w13 := (w12).sub ((((h.t11).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w14 := (w13).sub (((h.t11).mul (h.t6) h.scale (by decide) (by decide)).times h.two)
  have w15 := (w14).sub (((h.t11).mul (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w16 := (w15).sub ((((h.t2).mul (h.t7) h.scale (by decide) (by decide)).mul (h.v8) h.scale (by decide) (by decide)).times h.two)
  have w17 := (w16).sub ((((h.t2).cross (h.t9) h.scale (by decide) (by decide)).mul (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w18 := (w17).sub ((((h.t3).mul (h.t6) h.scale (by decide) (by decide)).mul (h.v8) h.scale (by decide) (by decide)).times h.two)
  have w19 := (w18).sub ((((h.t4).mul (h.t5) h.scale (by decide) (by decide)).mul (h.v8) h.scale (by decide) (by decide)).times h.two)
  have w20 := (w19).sub ((((h.t4).mul (h.t6) h.scale (by decide) (by decide)).mul (h.v7) h.scale (by decide) (by decide)).times h.two)
  have w21 := (w20).sub ((((h.t4).mul (h.t7) h.scale (by decide) (by decide)).mul (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w22 := (w21).sub ((((h.t4).mul (h.t9) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w23 := (w22).sub ((((h.t5).cross (h.t6) h.scale (by decide) (by decide)).mul (h.v6) h.scale (by decide) (by decide)).times h.two)
  have w24 := (w23).sub (((h.t6).cross (h.t6) h.scale (by decide) (by decide)).mul (h.v5) h.scale (by decide) (by decide))
  have w25 := (w24).sub ((((h.t6).mul (h.t7) h.scale (by decide) (by decide)).mul (h.v4) h.scale (by decide) (by decide)).times h.two)
  have w26 := (w25).sub ((((h.t6).cross (h.t9) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide)).times h.two)
  have w27 := (w26).sub (((h.t9).mul (h.v8) h.scale (by decide) (by decide)).times h.two)
  apply (w27).adjust
  · linear_combination -h.source.eq17
  · ring
  ring

#print axioms Data.p17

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
theorem Data.c0 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 14 (Upper.c0 V P)
      (- 40*x.a*(μ*x.d)^3+2*(μ*x.d)^2*(μ*x.f))
      (- 35/128*x.y 30^3*(μ*x.d)^2*x.z^3- 225/16*x.y 30^2*x.a*(μ*x.d)^2*x.z^2
     +21/32*x.y 30^2*(μ*x.d)*(μ*x.f)*x.z^2+7/8*x.y 30*x.y 28*(μ*x.d)^2*x.z
     +75/2*x.y 30*x.a^2*(μ*x.d)^2*x.z- 1/2*x.y 30*x.a*(μ*x.d)*(μ*x.f)*x.z- 1/8*x.y 30*(μ*x.f)^2*x.z
     +45*x.y 28*x.a*(μ*x.d)^2- 2*x.y 28*(μ*x.d)*(μ*x.f)- x.y 26*(μ*x.d)^2*x.z+100*x.a^3*(μ*x.d)^2
     - 6*x.a^2*(μ*x.d)*(μ*x.f)- 1/3*x.a*(μ*x.f)^2) := by
  have w0 := (h.p14).sub ((h.p12).mul (h.v2) h.scale (by decide) (by decide))
  apply (w0).adjust
  · unfold Upper.c0;ring
  · ring
  ring

#print axioms Data.c0

theorem Data.d0 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 15 (Upper.d0 V P)
      (- 40*x.b*(μ*x.d)^3+2*(μ*x.d)^2*(μ*x.g))
      (- 77/128*x.y 30^2*x.y 29*(μ*x.d)^2*x.z^2- 225/16*x.y 30^2*x.b*(μ*x.d)^2*x.z^2
     +21/32*x.y 30^2*(μ*x.d)*(μ*x.g)*x.z^2- 49/8*x.y 30*x.y 29*x.a*(μ*x.d)^2*x.z
     +7/12*x.y 30*x.y 29*(μ*x.d)*(μ*x.f)*x.z+5/8*x.y 30*x.y 27*(μ*x.d)^2*x.z^2
     +15*x.y 30*x.a*x.b*(μ*x.d)^2*x.z- 1/2*x.y 30*x.a*(μ*x.d)*(μ*x.g)*x.z+7/8*x.y 29*x.y 28*(μ*x.d)^2
     +15/2*x.y 29*x.a^2*(μ*x.d)^2- 1/24*x.y 29*(μ*x.f)^2+45*x.y 28*x.b*(μ*x.d)^2
     - 2*x.y 28*(μ*x.d)*(μ*x.g)+7*x.y 27*x.a*(μ*x.d)^2*x.z- 2/3*x.y 27*(μ*x.d)*(μ*x.f)*x.z
     - x.y 25*(μ*x.d)^2+780*x.a^2*x.b*(μ*x.d)^2- 6*x.a^2*(μ*x.d)*(μ*x.g)- 80*x.a*x.b*(μ*x.d)*(μ*x.f)
     +5/3*x.b*(μ*x.f)^2) := by
  have w0 := (h.p15).sub ((h.p12).mul (h.v3) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((h.p9).cross (h.v6) h.scale (by decide) (by decide))
  apply (w1).adjust
  · unfold Upper.d0;ring
  · ring
  ring

#print axioms Data.d0

theorem Data.c1 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 10 (Upper.c1 V W L)
      (- 60*x.a*(μ*x.d)^2+5*(μ*x.d)*(μ*x.f))
      (- 35/128*x.y 30^3*(μ*x.d)*x.z^3- 225/16*x.y 30^2*x.a*(μ*x.d)*x.z^2+41/64*x.y 30^2*(μ*x.f)*x.z^2
     +7/8*x.y 30*x.y 28*(μ*x.d)*x.z+75/2*x.y 30*x.a^2*(μ*x.d)*x.z- 5/4*x.y 30*x.a*(μ*x.f)*x.z
     +45*x.y 28*x.a*(μ*x.d)- 2*x.y 28*(μ*x.f)- x.y 26*(μ*x.d)*x.z+100*x.a^3*(μ*x.d)- 15*x.a^2*(μ*x.f)) := by
  have w0 := (h.l10).add (((h.l6).cross (h.v2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide))
  have w1 := (w0).sub ((h.l6).mul (h.v4) h.scale (by decide) (by decide))
  have w2 := (w1).sub ((h.l8).mul (h.w2) h.scale (by decide) (by decide))
  apply (w2).adjust
  · unfold Upper.c1;ring
  · ring
  ring

#print axioms Data.c1

theorem Data.d1 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 11 (Upper.d1 V W P L)
      (- 60*x.b*(μ*x.d)^2+5*(μ*x.d)*(μ*x.g))
      (- 77/128*x.y 30^2*x.y 29*(μ*x.d)*x.z^2- 225/16*x.y 30^2*x.b*(μ*x.d)*x.z^2+41/64*x.y 30^2*(μ*x.g)*x.z^2
     - 49/8*x.y 30*x.y 29*x.a*(μ*x.d)*x.z+7/24*x.y 30*x.y 29*(μ*x.f)*x.z
     +5/8*x.y 30*x.y 27*(μ*x.d)*x.z^2+15*x.y 30*x.a*x.b*(μ*x.d)*x.z- 5/4*x.y 30*x.a*(μ*x.g)*x.z
     +1/16*x.y 30*(μ*x.e)*x.z+7/8*x.y 29*x.y 28*(μ*x.d)+15/2*x.y 29*x.a^2*(μ*x.d)
     +45*x.y 28*x.b*(μ*x.d)- 2*x.y 28*(μ*x.g)+7*x.y 27*x.a*(μ*x.d)*x.z- 1/3*x.y 27*(μ*x.f)*x.z
     - x.y 25*(μ*x.d)+780*x.a^2*x.b*(μ*x.d)- 15*x.a^2*(μ*x.g)- 40*x.a*x.b*(μ*x.f)- 5/2*x.a*(μ*x.e)) := by
  have w0 := (h.l11).add (((h.l6).mul (h.v3) h.scale (by decide) (by decide)).cross (h.w2) h.scale (by decide) (by decide))
  have w1 := (w0).add ((h.l9).cross (h.v2) h.scale (by decide) (by decide))
  have w2 := (w1).add ((h.p9).cross (h.v2) h.scale (by decide) (by decide))
  have w3 := (w2).sub ((h.l6).cross (h.v5) h.scale (by decide) (by decide))
  have w4 := (w3).sub ((h.l7).mul (h.v4) h.scale (by decide) (by decide))
  have w5 := (w4).sub ((h.l8).mul (h.w3) h.scale (by decide) (by decide))
  have w6 := (w5).sub ((h.l9).cross (h.w2) h.scale (by decide) (by decide))
  have w7 := (w6).sub ((h.p9).cross (h.w2) h.scale (by decide) (by decide))
  apply (w7).adjust
  · unfold Upper.d1;ring
  · ring
  ring

#print axioms Data.d1

theorem Data.c2 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 6 (Upper.c2 V W L)
      (- 40*x.a*(μ*x.d)+5/3*(μ*x.f))
      (- 35/384*x.y 30^3*x.z^3- 75/16*x.y 30^2*x.a*x.z^2+7/24*x.y 30*x.y 28*x.z+25/2*x.y 30*x.a^2*x.z
     +15*x.y 28*x.a- 1/3*x.y 26*x.z+100/3*x.a^3) := by
  have w0 := (h.l6).add ((h.v2).mul (h.w4) h.scale (by decide) (by decide))
  have w1 := (w0).add ((h.v4).mul (h.w2) h.scale (by decide) (by decide))
  have w2 := (w1).add (((h.w2).cross (h.w2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide))
  have w3 := (w2).sub (((h.v2).cross (h.w2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide))
  have w4 := (w3).sub (h.v6)
  have w5 := (w4).sub (((h.w2).mul (h.w4) h.scale (by decide) (by decide)).times h.two)
  apply (w5).adjust
  · unfold Upper.c2;ring
  · ring
  ring

#print axioms Data.c2

theorem Data.d2 (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 7 (Upper.d2 V W L)
      (- 40*x.b*(μ*x.d)+5/3*(μ*x.g))
      (- 77/384*x.y 30^2*x.y 29*x.z^2- 75/16*x.y 30^2*x.b*x.z^2- 49/24*x.y 30*x.y 29*x.a*x.z
     +5/24*x.y 30*x.y 27*x.z^2+5*x.y 30*x.a*x.b*x.z+7/24*x.y 29*x.y 28+5/2*x.y 29*x.a^2+15*x.y 28*x.b
     +7/3*x.y 27*x.a*x.z- 1/3*x.y 25+260*x.a^2*x.b) := by
  have w0 := (h.l7).add (((h.v2).cross (h.v2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide))
  have w1 := (w0).add (((h.v2).mul (h.v3) h.scale (by decide) (by decide)).cross (h.w2) h.scale (by decide) (by decide))
  have w2 := (w1).add ((h.v3).mul (h.w4) h.scale (by decide) (by decide))
  have w3 := (w2).add ((h.v4).mul (h.w3) h.scale (by decide) (by decide))
  have w4 := (w3).add ((h.v5).cross (h.w2) h.scale (by decide) (by decide))
  have w5 := (w4).add ((((h.w2).cross (h.w2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).times h.three)
  have w6 := (w5).sub ((h.v2).cross (h.v5) h.scale (by decide) (by decide))
  have w7 := (w6).sub ((((h.v2).cross (h.w2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).times h.four)
  have w8 := (w7).sub (((h.v3).mul (h.w2) h.scale (by decide) (by decide)).cross (h.w2) h.scale (by decide) (by decide))
  have w9 := (w8).sub (h.v7)
  have w10 := (w9).sub (((h.w3).mul (h.w4) h.scale (by decide) (by decide)).times h.two)
  apply (w10).adjust
  · unfold Upper.d2;ring
  · ring
  ring

#print axioms Data.d2

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}


theorem Mark.project {n : ℕ} {u p r : K} (h : Mark v μ δ I J n u p r) {A : Γ}
    (ha : v p≤A) (k : δ*width I J n≤A) : v (μ^(layer n)*u)≤A := by
  have b := v.map_add_le (h.line.delta.trans k) ha
  rwa [sub_add_cancel] at b

theorem box {a d f : K} {A : Γ} (b : Scale v μ δ I J)
    (u : v a≤A) (t : v d≤1) (s : v f≤A) :
    v (-40*a*d^3+2*d^2*f)≤A ∧ v (-60*a*d^2+5*d*f)≤A ∧ v (-40*a*d+5/3*f)≤A := by
  have k2 : v 2=1 := by simpa only [Nat.cast_ofNat] using b.num 2 (by decide)
  have k3 : v 3=1 := by simpa only [Nat.cast_ofNat] using b.num 3 (by decide)
  have k5 : v 5=1 := by simpa only [Nat.cast_ofNat] using b.num 5 (by decide)
  have k40 : v 40=1 := by simpa only [Nat.cast_ofNat] using b.num 40 (by decide)
  have k60 : v 60=1 := by simpa only [Nat.cast_ofNat] using b.num 60 (by decide)
  have mul (x y : K) (e : v x≤A) (l : v y≤1) : v (x*y)≤A := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le l).trans e
  refine ⟨v.map_add_le ?_ ?_,v.map_add_le ?_ ?_,v.map_add_le ?_ ?_⟩
  · exact mul _ _ (by rw [map_mul,v.map_neg,k40,one_mul];exact u)
      (by rw [map_pow];exact pow_le_one₀ zero_le t)
  · rw [mul_comm _ f]
    exact mul _ _ s (by rw [map_mul,k2,one_mul,map_pow];exact pow_le_one₀ zero_le t)
  · exact mul _ _ (by rw [map_mul,v.map_neg,k60,one_mul];exact u)
      (by rw [map_pow];exact pow_le_one₀ zero_le t)
  · rw [mul_comm _ f]
    exact mul _ _ s (by rw [map_mul,k5,one_mul];exact t)
  · exact mul _ _ (by rw [map_mul,v.map_neg,k40,one_mul];exact u) t
  rw [map_mul,map_div₀,k5,k3,div_one,one_mul]
  exact s

theorem Data.reciprocal [CharZero K] {A B : Γ} (h : Data v μ δ I J x Y T V W P L)
    (aa : 0<A) (bb : 0<B) (i : A≤I) (j : B≤J)
    (ab : δ*I*J≤A*B) (a : v x.a≤A) (b : v x.b≤B)
    (f : v (μ*x.f)≤A) (g : v (μ*x.g)≤B) :
    v (μ^3*Upper.c0 V P)≤A ∧ v (μ^2*Upper.c1 V W L)≤A ∧ v (μ*Upper.c2 V W L)≤A ∧
    v (μ^3*Upper.d0 V P)≤B ∧ v (μ^2*Upper.d1 V W P L)≤B ∧ v (μ*Upper.d2 V W L)≤B := by
  obtain ⟨c0,c1,c2⟩ := box h.scale a h.d f
  obtain ⟨d0,d1,d2⟩ := box h.scale b h.d g
  have ai : δ*I≤A := (mul_le_mul_iff_left₀ bb).mp
    ((mul_le_mul_of_nonneg_left j zero_le).trans ab)
  have bj : δ*J≤B := by
    apply (mul_le_mul_iff_right₀ aa).mp
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right i zero_le) zero_le).trans
      (by rw [←mul_assoc];exact ab)
  refine ⟨h.c0.project c0 ai,h.c1.project c1 ai,?_,h.d0.project d0 bj,h.d1.project d1 bj,?_⟩
  · have e := h.c2.project c2 ai
    rwa [show layer 6=1 by decide,pow_one] at e
  have e := h.d2.project d2 bj
  rwa [show layer 7=1 by decide,pow_one] at e

#print axioms Mark.project
#print axioms box
#print axioms Data.reciprocal
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
