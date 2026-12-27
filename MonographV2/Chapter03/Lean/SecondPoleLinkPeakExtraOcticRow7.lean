import SecondPoleLinkPeakExtraOcticNarrow

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}

theorem piece7x0 [CharZero K] (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 25 (- 2*L 6*r*t- 1/4*O 10*Y 29- 1/4*O 9*Y 30+O 7+1/4*P 8*Y 30*r+1/4*P 8*Y 29*s+1/4*P 7*Y 30*s- P 7*c
      - P 6*r- P 5*s- 1/4*P 11*T 8*Y 30*s+1/4*P 11*V 6*Y 30*c- 1/2*V 6*Y 30*r*s+2*V 6*c*r+2*V 5*c*s
      +2*V 4*r*s- 1/2*Y 30*c*r- 1/2*Y 29*c*s)
      (- 7/8*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)^2*x.z- 7/24*x.y 30*x.y 29*(μ*x.d)^5*x.z
      +x.y 27*(μ^3*c)*(μ*x.d)^2*x.z+1/3*x.y 27*(μ*x.d)^5*x.z+120*x.a*x.b*(μ^3*c)*(μ*x.d)^2
      - 216*x.a*x.b*(μ*x.d)^5- 4*x.a*(μ^3*c)*(μ^2*r)+14*x.a*(μ*x.d)^4*(μ*x.g)+32*x.a*(μ*x.d)^3*(μ^2*r)
      - 4*x.b*(μ^3*c)*(μ^2*s)+14*x.b*(μ*x.d)^4*(μ*x.f)+32*x.b*(μ*x.d)^3*(μ^2*s)
      +2*(μ^3*c)*(μ*x.d)*(μ*x.e)- 2/3*(μ^3*c)*(μ*x.f)*(μ*x.g)+1/2*(μ*x.d)^4*(μ*x.e)
      - 8/9*(μ*x.d)^3*(μ*x.f)*(μ*x.g)- 2*(μ*x.d)^2*(μ*x.f)*(μ^2*r)- 2*(μ*x.d)^2*(μ*x.g)*(μ^2*s)
      - 4*(μ*x.d)*(μ^2*r)*(μ^2*s)- 2*(μ*x.f)*(μ^2*r)*(μ^2*t))
      (203/512*x.y 30^3*x.y 29*(μ^3*c)*(μ*x.d)*x.z^3+539/3072*x.y 30^3*x.y 29*(μ*x.d)^4*x.z^3
      +35/64*x.y 30^3*x.b*(μ^3*c)*(μ*x.d)*x.z^3- 245/128*x.y 30^3*x.b*(μ*x.d)^4*x.z^3
      +35/288*x.y 30^3*(μ*x.d)^3*(μ*x.g)*x.z^3+35/128*x.y 30^3*(μ*x.d)^2*(μ^2*r)*x.z^3
      +133/64*x.y 30^2*x.y 29*x.a*(μ^3*c)*(μ*x.d)*x.z^2- 1925/384*x.y 30^2*x.y 29*x.a*(μ*x.d)^4*x.z^2
      +175/576*x.y 30^2*x.y 29*(μ*x.d)^3*(μ*x.f)*x.z^2+105/128*x.y 30^2*x.y 29*(μ*x.d)^2*(μ^2*s)*x.z^2
      - 27/64*x.y 30^2*x.y 27*(μ^3*c)*(μ*x.d)*x.z^3- 71/384*x.y 30^2*x.y 27*(μ*x.d)^4*x.z^3
      +225/8*x.y 30^2*x.a*x.b*(μ^3*c)*(μ*x.d)*x.z^2- 1965/16*x.y 30^2*x.a*x.b*(μ*x.d)^4*x.z^2
      +341/48*x.y 30^2*x.a*(μ*x.d)^3*(μ*x.g)*x.z^2+99/8*x.y 30^2*x.a*(μ*x.d)^2*(μ^2*r)*x.z^2
      +341/48*x.y 30^2*x.b*(μ*x.d)^3*(μ*x.f)*x.z^2+99/8*x.y 30^2*x.b*(μ*x.d)^2*(μ^2*s)*x.z^2
      +25/64*x.y 30^2*(μ^3*c)*(μ*x.e)*x.z^2+17/64*x.y 30^2*(μ*x.d)^3*(μ*x.e)*x.z^2
      - 19/48*x.y 30^2*(μ*x.d)^2*(μ*x.f)*(μ*x.g)*x.z^2- 21/32*x.y 30^2*(μ*x.d)*(μ*x.f)*(μ^2*r)*x.z^2
      - 21/32*x.y 30^2*(μ*x.d)*(μ*x.g)*(μ^2*s)*x.z^2- 25/32*x.y 30^2*(μ^2*r)*(μ^2*s)*x.z^2
      - 21/32*x.y 30*x.y 29*x.y 28*(μ^3*c)*(μ*x.d)*x.z- 21/64*x.y 30*x.y 29*x.y 28*(μ*x.d)^4*x.z
      +21/8*x.y 30*x.y 29*x.a^2*(μ^3*c)*(μ*x.d)*x.z- 2303/48*x.y 30*x.y 29*x.a^2*(μ*x.d)^4*x.z
      +553/72*x.y 30*x.y 29*x.a*(μ*x.d)^3*(μ*x.f)*x.z+49/8*x.y 30*x.y 29*x.a*(μ*x.d)^2*(μ^2*s)*x.z
      - 7/24*x.y 30*x.y 29*(μ*x.d)^2*(μ*x.f)^2*x.z- 7/12*x.y 30*x.y 29*(μ*x.d)*(μ*x.f)*(μ^2*s)*x.z
      - 7/4*x.y 30*x.y 28*x.b*(μ^3*c)*(μ*x.d)*x.z+49/8*x.y 30*x.y 28*x.b*(μ*x.d)^4*x.z
      - 7/18*x.y 30*x.y 28*(μ*x.d)^3*(μ*x.g)*x.z- 7/8*x.y 30*x.y 28*(μ*x.d)^2*(μ^2*r)*x.z
      - 9/4*x.y 30*x.y 27*x.a*(μ^3*c)*(μ*x.d)*x.z^2+127/24*x.y 30*x.y 27*x.a*(μ*x.d)^4*x.z^2
      - 23/72*x.y 30*x.y 27*(μ*x.d)^3*(μ*x.f)*x.z^2- 7/8*x.y 30*x.y 27*(μ*x.d)^2*(μ^2*s)*x.z^2
      +3/4*x.y 30*x.y 25*(μ^3*c)*(μ*x.d)*x.z+3/8*x.y 30*x.y 25*(μ*x.d)^4*x.z
      - 75*x.y 30*x.a^2*x.b*(μ^3*c)*(μ*x.d)*x.z+585/2*x.y 30*x.a^2*x.b*(μ*x.d)^4*x.z
      - 7*x.y 30*x.a^2*(μ*x.d)^3*(μ*x.g)*x.z- 57/2*x.y 30*x.a^2*(μ*x.d)^2*(μ^2*r)*x.z
      +8*x.y 30*x.a*x.b*(μ*x.d)^3*(μ*x.f)*x.z- 36*x.y 30*x.a*x.b*(μ*x.d)^2*(μ^2*s)*x.z
      - 3/4*x.y 30*x.a*(μ^3*c)*(μ*x.e)*x.z+3/4*x.y 30*x.a*(μ*x.d)^3*(μ*x.e)*x.z
      - 13/6*x.y 30*x.a*(μ*x.d)^2*(μ*x.f)*(μ*x.g)*x.z+1/2*x.y 30*x.a*(μ*x.d)*(μ*x.g)*(μ^2*s)*x.z
      +3/2*x.y 30*x.a*(μ^2*r)*(μ^2*s)*x.z- 7/4*x.y 30*x.b*(μ*x.d)^2*(μ*x.f)^2*x.z
      - 1/2*x.y 30*x.b*(μ*x.d)*(μ*x.f)*(μ^2*s)*x.z- 1/2*x.y 30*(μ*x.d)*(μ*x.e)*(μ^2*s)*x.z
      +1/6*x.y 30*(μ*x.d)*(μ*x.f)^2*(μ*x.g)*x.z+1/8*x.y 30*(μ*x.f)^2*(μ^2*r)*x.z
      +1/6*x.y 30*(μ*x.f)*(μ*x.g)*(μ^2*s)*x.z- 7/4*x.y 29*x.y 28*x.a*(μ^3*c)*(μ*x.d)
      +49/8*x.y 29*x.y 28*x.a*(μ*x.d)^4- 7/18*x.y 29*x.y 28*(μ*x.d)^3*(μ*x.f)
      - 7/8*x.y 29*x.y 28*(μ*x.d)^2*(μ^2*s)+3/4*x.y 29*x.y 26*(μ^3*c)*(μ*x.d)*x.z
      +3/8*x.y 29*x.y 26*(μ*x.d)^4*x.z- 5*x.y 29*x.a^3*(μ^3*c)*(μ*x.d)+75/2*x.y 29*x.a^3*(μ*x.d)^4
      - 15/2*x.y 29*x.a^2*(μ*x.d)^2*(μ^2*s)- 7/12*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)^2
      +1/36*x.y 29*(μ*x.d)*(μ*x.f)^3+1/24*x.y 29*(μ*x.f)^2*(μ^2*s)- 90*x.y 28*x.a*x.b*(μ^3*c)*(μ*x.d)
      +435*x.y 28*x.a*x.b*(μ*x.d)^4- 74/3*x.y 28*x.a*(μ*x.d)^3*(μ*x.g)
      - 39*x.y 28*x.a*(μ*x.d)^2*(μ^2*r)- 74/3*x.y 28*x.b*(μ*x.d)^3*(μ*x.f)
      - 39*x.y 28*x.b*(μ*x.d)^2*(μ^2*s)- x.y 28*(μ^3*c)*(μ*x.e)- 1/2*x.y 28*(μ*x.d)^3*(μ*x.e)
      +4/3*x.y 28*(μ*x.d)^2*(μ*x.f)*(μ*x.g)+2*x.y 28*(μ*x.d)*(μ*x.f)*(μ^2*r)
      +2*x.y 28*(μ*x.d)*(μ*x.g)*(μ^2*s)+2*x.y 28*(μ^2*r)*(μ^2*s)- 3*x.y 27*x.a^2*(μ^3*c)*(μ*x.d)*x.z
      +329/6*x.y 27*x.a^2*(μ*x.d)^4*x.z- 79/9*x.y 27*x.a*(μ*x.d)^3*(μ*x.f)*x.z
      - 7*x.y 27*x.a*(μ*x.d)^2*(μ^2*s)*x.z+1/3*x.y 27*(μ*x.d)^2*(μ*x.f)^2*x.z
      +2/3*x.y 27*(μ*x.d)*(μ*x.f)*(μ^2*s)*x.z+2*x.y 26*x.b*(μ^3*c)*(μ*x.d)*x.z
      - 7*x.y 26*x.b*(μ*x.d)^4*x.z+4/9*x.y 26*(μ*x.d)^3*(μ*x.g)*x.z+x.y 26*(μ*x.d)^2*(μ^2*r)*x.z
      +2*x.y 25*x.a*(μ^3*c)*(μ*x.d)- 7*x.y 25*x.a*(μ*x.d)^4+4/9*x.y 25*(μ*x.d)^3*(μ*x.f)
      +x.y 25*(μ*x.d)^2*(μ^2*s)- x.y 23*(μ^3*c)*(μ*x.d)*x.z- 1/2*x.y 23*(μ*x.d)^4*x.z
      - 200*x.a^3*x.b*(μ^3*c)*(μ*x.d)+5060*x.a^3*x.b*(μ*x.d)^4- 436/9*x.a^3*(μ*x.d)^3*(μ*x.g)
      - 64*x.a^3*(μ*x.d)^2*(μ^2*r)- 2132/3*x.a^2*x.b*(μ*x.d)^3*(μ*x.f)
      - 744*x.a^2*x.b*(μ*x.d)^2*(μ^2*s)- 3*x.a^2*(μ^3*c)*(μ*x.e)+97*x.a^2*(μ*x.d)^3*(μ*x.e)
      - 6*x.a^2*(μ*x.d)*(μ*x.f)*(μ^2*r)+6*x.a^2*(μ*x.d)*(μ*x.g)*(μ^2*s)+6*x.a^2*(μ^2*r)*(μ^2*s)
      +32*x.a*x.b*(μ*x.d)^2*(μ*x.f)^2+68*x.a*x.b*(μ*x.d)*(μ*x.f)*(μ^2*s)
      - 14*x.a*(μ*x.d)^2*(μ*x.e)*(μ*x.f)- 10*x.a*(μ*x.d)*(μ*x.e)*(μ^2*s)
      - 2/9*x.a*(μ*x.d)*(μ*x.f)^2*(μ*x.g)+x.a*(μ*x.f)^2*(μ^2*r)- 20/27*x.b*(μ*x.d)*(μ*x.f)^3
      - x.b*(μ*x.f)^2*(μ^2*s)+1/2*(μ*x.d)*(μ*x.e)*(μ*x.f)^2+2/3*(μ*x.e)*(μ*x.f)*(μ^2*s)
      +4/81*(μ*x.f)^3*(μ*x.g)) := by
  have y2 : Mark v μ δ I J 2 (Y 30) (x.y 30*x.z) (0) := h.tag 30
  have y3 : Mark v μ δ I J 3 (Y 29) (x.y 29) (0) := h.tag 29
  have k0 : v (1/4:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 4 (by decide) (by decide)
  have k1 : v 2=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 2 (by decide)
  have k2 : v (1/2:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 2 (by decide) (by decide)
  have a1 := (lowero25 l h).add ((((h.p12).mul (y2) h.scale (by decide) (by decide)).mul (b.r11) h.scale (by decide) (by decide)).times k0)
  have a2 := (a1).add ((((h.p12).mul (y3) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k0)
  have a3 := (a2).add ((((h.p13).cross (y2) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k0)
  have a4 := (a3).add (((((h.p9).cross (h.v2) h.scale (by decide) (by decide)).mul (y2) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).times k0)
  have a5 := (a4).add ((((h.v2).mul (b.c12) h.scale (by decide) (by decide)).mul (b.r11) h.scale (by decide) (by decide)).times k1)
  have a6 := (a5).add ((((h.v3).mul (b.c12) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k1)
  have a7 := (a6).add ((((h.v4).mul (b.r11) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k1)
  have a8 := (a7).sub ((((h.l6).mul (b.r11) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a9 := (a8).sub (((lowero22 l h).mul (y3) h.scale (by decide) (by decide)).times k0)
  have a10 := (a9).sub (((lowero23 l h).mul (y2) h.scale (by decide) (by decide)).times k0)
  have a11 := (a10).sub ((h.p13).mul (b.c12) h.scale (by decide) (by decide))
  have a12 := (a11).sub ((h.p14).mul (b.r11) h.scale (by decide) (by decide))
  have a13 := (a12).sub ((h.p15).mul (b.s10) h.scale (by decide) (by decide))
  have a14 := (a13).sub (((((h.p9).mul (h.t4) h.scale (by decide) (by decide)).cross (y2) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k0)
  have a15 := (a14).sub (((((h.v2).cross (y2) h.scale (by decide) (by decide)).mul (b.r11) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k2)
  have a16 := (a15).sub ((((y2).mul (b.c12) h.scale (by decide) (by decide)).mul (b.r11) h.scale (by decide) (by decide)).times k2)
  have a17 := (a16).sub ((((y3).mul (b.c12) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k2)
  apply (a17).adjust
  · ring
  · ring
  ring

#print axioms piece7x0

theorem piece7x1 [CharZero K] (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 25 (- 2*L 5*s*t+P 8*T 7*t- 1/4*P 8*V 6*Y 29*t- 1/4*P 8*V 5*Y 30*t+1/4*P 7*W 2*Y 30*t- P 7*W 0*t- P 6*W 1*t
      +1/4*P 6*Y 29*t- P 5*W 2*t+1/4*P 5*Y 30*t- P 3*t- 1/4*P 11*T 6*Y 30*t+P 11*T 6*s
      +1/4*P 11*V 6*W 0*Y 30*t- T 7*s^2+V 3*s^2+1/4*W 2*Y 29*s^2+1/4*W 1*Y 30*s^2)
      (- 7/6*x.y 30*x.y 29*(μ*x.d)^3*(μ^2*t)*x.z+4/3*x.y 27*(μ*x.d)^3*(μ^2*t)*x.z
      +28*x.a*(μ*x.d)^2*(μ*x.g)*(μ^2*t)+28*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)+3*(μ*x.d)^2*(μ*x.e)*(μ^2*t)
      - 4*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*t)- 2*(μ*x.g)*(μ^2*s)*(μ^2*t))
      (21/128*x.y 30^3*x.y 29*(μ*x.d)^2*(μ^2*t)*x.z^3+35/192*x.y 30^3*(μ*x.d)*(μ*x.g)*(μ^2*t)*x.z^3
      +7/16*x.y 30^2*x.y 29*x.a*(μ*x.d)^2*(μ^2*t)*x.z^2
      +119/192*x.y 30^2*x.y 29*(μ*x.d)*(μ*x.f)*(μ^2*t)*x.z^2
      - 5/32*x.y 30^2*x.y 27*(μ*x.d)^2*(μ^2*t)*x.z^3+15/4*x.y 30^2*x.a*x.b*(μ*x.d)^2*(μ^2*t)*x.z^2
      +87/16*x.y 30^2*x.a*(μ*x.d)*(μ*x.g)*(μ^2*t)*x.z^2
      +87/16*x.y 30^2*x.b*(μ*x.d)*(μ*x.f)*(μ^2*t)*x.z^2+63/64*x.y 30^2*(μ*x.d)*(μ*x.e)*(μ^2*t)*x.z^2
      - 35/96*x.y 30^2*(μ*x.f)*(μ*x.g)*(μ^2*t)*x.z^2+7/32*x.y 30*x.y 29*x.y 28*(μ*x.d)^2*(μ^2*t)*x.z
      +7/4*x.y 30*x.y 29*x.a^2*(μ*x.d)^2*(μ^2*t)*x.z+7/6*x.y 30*x.y 29*x.a*(μ*x.d)*(μ*x.f)*(μ^2*t)*x.z
      - 7/72*x.y 30*x.y 29*(μ*x.f)^2*(μ^2*t)*x.z- 7/12*x.y 30*x.y 28*(μ*x.d)*(μ*x.g)*(μ^2*t)*x.z
      - 1/2*x.y 30*x.y 27*x.a*(μ*x.d)^2*(μ^2*t)*x.z^2- 2/3*x.y 30*x.y 27*(μ*x.d)*(μ*x.f)*(μ^2*t)*x.z^2
      +3/4*x.y 30*x.y 25*(μ*x.d)^2*(μ^2*t)*x.z+90*x.y 30*x.a^2*x.b*(μ*x.d)^2*(μ^2*t)*x.z
      - 22*x.y 30*x.a^2*(μ*x.d)*(μ*x.g)*(μ^2*t)*x.z- 37*x.y 30*x.a*x.b*(μ*x.d)*(μ*x.f)*(μ^2*t)*x.z
      - 3/4*x.y 30*x.a*(μ*x.d)*(μ*x.e)*(μ^2*t)*x.z+2*x.y 30*x.a*(μ*x.f)*(μ*x.g)*(μ^2*t)*x.z
      +3/4*x.y 30*x.b*(μ*x.f)^2*(μ^2*t)*x.z+1/4*x.y 30*x.b*(μ^2*s)^2*x.z
      +1/4*x.y 30*(μ*x.d)*(μ*x.e)*(μ^2*s)*x.z- 1/4*x.y 30*(μ*x.e)*(μ*x.f)*(μ^2*t)*x.z
      - 7/12*x.y 29*x.y 28*(μ*x.d)*(μ*x.f)*(μ^2*t)+3/4*x.y 29*x.y 26*(μ*x.d)^2*(μ^2*t)*x.z
      +10*x.y 29*x.a^3*(μ*x.d)^2*(μ^2*t)- 5*x.y 29*x.a^2*(μ*x.d)*(μ*x.f)*(μ^2*t)
      +1/4*x.y 29*x.a*(μ*x.f)^2*(μ^2*t)+1/4*x.y 29*x.a*(μ^2*s)^2- x.y 28*x.y 27*(μ*x.d)^2*(μ^2*t)*x.z
      - 30*x.y 28*x.a*x.b*(μ*x.d)^2*(μ^2*t)- 18*x.y 28*x.a*(μ*x.d)*(μ*x.g)*(μ^2*t)
      - 18*x.y 28*x.b*(μ*x.d)*(μ*x.f)*(μ^2*t)- 3*x.y 28*(μ*x.d)*(μ*x.e)*(μ^2*t)
      +4/3*x.y 28*(μ*x.f)*(μ*x.g)*(μ^2*t)- 2*x.y 27*x.a^2*(μ*x.d)^2*(μ^2*t)*x.z
      - 4/3*x.y 27*x.a*(μ*x.d)*(μ*x.f)*(μ^2*t)*x.z+1/9*x.y 27*(μ*x.f)^2*(μ^2*t)*x.z
      +2/3*x.y 26*(μ*x.d)*(μ*x.g)*(μ^2*t)*x.z+2/3*x.y 25*(μ*x.d)*(μ*x.f)*(μ^2*t)
      - x.y 23*(μ*x.d)^2*(μ^2*t)*x.z- 92/3*x.a^3*(μ*x.d)*(μ*x.g)*(μ^2*t)
      - 84*x.a^2*x.b*(μ*x.d)*(μ*x.f)*(μ^2*t)- 9*x.a^2*(μ*x.d)*(μ*x.e)*(μ^2*t)
      +2*x.a^2*(μ*x.f)*(μ*x.g)*(μ^2*t)+16/3*x.a*x.b*(μ*x.f)^2*(μ^2*t)+12*x.a*x.b*(μ^2*s)^2
      - 2*x.a*(μ*x.d)*(μ*x.e)*(μ^2*s)+1/3*(μ*x.e)*(μ*x.f)*(μ^2*s)) := by
  have y2 : Mark v μ δ I J 2 (Y 30) (x.y 30*x.z) (0) := h.tag 30
  have y3 : Mark v μ δ I J 3 (Y 29) (x.y 29) (0) := h.tag 29
  have k0 : v (1/4:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 4 (by decide) (by decide)
  have k1 : v 2=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 2 (by decide)
  have a1 := (((h.p12).mul (h.t5) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).add (((((h.p13).cross (h.w2) h.scale (by decide) (by decide)).mul (y2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a2 := (a1).add ((((h.p14).mul (y3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a3 := (a2).add ((((h.p15).mul (y2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a4 := (a3).add (((h.p9).cross (h.t6) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide))
  have a5 := (a4).add ((((((h.p9).cross (h.v2) h.scale (by decide) (by decide)).mul (h.w4) h.scale (by decide) (by decide)).mul (y2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a6 := (a5).add (((h.v5).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide))
  have a7 := (a6).add (((((h.w2).mul (y3) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k0)
  have a8 := (a7).add (((((h.w3).mul (y2) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k0)
  have a9 := (a8).sub ((((h.l7).mul (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a10 := (a9).sub (((((h.p12).mul (h.v2) h.scale (by decide) (by decide)).mul (y3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a11 := (a10).sub (((((h.p12).mul (h.v3) h.scale (by decide) (by decide)).mul (y2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a12 := (a11).sub (((h.p13).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a13 := (a12).sub (((h.p14).mul (h.w3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a14 := (a13).sub (((h.p15).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a15 := (a14).sub ((h.p17).mul (b.t8) h.scale (by decide) (by decide))
  have a16 := (a15).sub (((((h.p9).cross (h.t6) h.scale (by decide) (by decide)).mul (y2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a17 := (a16).sub (((h.t5).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide))
  apply (a17).adjust
  · ring
  · ring
  ring

#print axioms piece7x1

theorem piece7x2 [CharZero K] (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 25 (- L 6*W 1*t^2+1/4*L 6*Y 29*t^2- L 5*W 2*t^2+1/4*L 5*Y 30*t^2- L 3*t^2+P 11*t^2)
      (- 7/8*x.y 30*x.y 29*(μ*x.d)*(μ^2*t)^2*x.z+x.y 27*(μ*x.d)*(μ^2*t)^2*x.z+120*x.a*x.b*(μ*x.d)*(μ^2*t)^2
      - 6*x.a*(μ*x.g)*(μ^2*t)^2- 6*x.b*(μ*x.f)*(μ^2*t)^2+3/2*(μ*x.e)*(μ^2*t)^2)
      (203/1024*x.y 30^3*x.y 29*(μ^2*t)^2*x.z^3+35/128*x.y 30^3*x.b*(μ^2*t)^2*x.z^3
      +133/128*x.y 30^2*x.y 29*x.a*(μ^2*t)^2*x.z^2- 27/128*x.y 30^2*x.y 27*(μ^2*t)^2*x.z^3
      +225/16*x.y 30^2*x.a*x.b*(μ^2*t)^2*x.z^2- 21/64*x.y 30*x.y 29*x.y 28*(μ^2*t)^2*x.z
      +21/16*x.y 30*x.y 29*x.a^2*(μ^2*t)^2*x.z- 7/8*x.y 30*x.y 28*x.b*(μ^2*t)^2*x.z
      - 9/8*x.y 30*x.y 27*x.a*(μ^2*t)^2*x.z^2+3/8*x.y 30*x.y 25*(μ^2*t)^2*x.z
      - 75/2*x.y 30*x.a^2*x.b*(μ^2*t)^2*x.z- 7/8*x.y 29*x.y 28*x.a*(μ^2*t)^2
      +3/8*x.y 29*x.y 26*(μ^2*t)^2*x.z- 5/2*x.y 29*x.a^3*(μ^2*t)^2- 45*x.y 28*x.a*x.b*(μ^2*t)^2
      - 3/2*x.y 27*x.a^2*(μ^2*t)^2*x.z+x.y 26*x.b*(μ^2*t)^2*x.z+x.y 25*x.a*(μ^2*t)^2
      - 1/2*x.y 23*(μ^2*t)^2*x.z- 100*x.a^3*x.b*(μ^2*t)^2) := by
  have y2 : Mark v μ δ I J 2 (Y 30) (x.y 30*x.z) (0) := h.tag 30
  have y3 : Mark v μ δ I J 3 (Y 29) (x.y 29) (0) := h.tag 29
  have k0 : v (1/4:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 4 (by decide) (by decide)
  have a1 := (((((h.l6).mul (y3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0).add (((((h.l7).mul (y2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a2 := (a1).add (((h.p9).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a3 := (a2).sub ((((h.l6).mul (h.w3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a4 := (a3).sub ((((h.l7).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a5 := (a4).sub (((h.l9).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  apply (a5).adjust
  · ring
  · ring
  ring

#print axioms piece7x2

def main7 (x : Upper.Raw K) (μ t c s r : K) := - 7/8*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)^2*x.z- 7/24*x.y 30*x.y 29*(μ*x.d)^5*x.z
      - 7/6*x.y 30*x.y 29*(μ*x.d)^3*(μ^2*t)*x.z- 7/8*x.y 30*x.y 29*(μ*x.d)*(μ^2*t)^2*x.z
      +x.y 27*(μ^3*c)*(μ*x.d)^2*x.z+1/3*x.y 27*(μ*x.d)^5*x.z+4/3*x.y 27*(μ*x.d)^3*(μ^2*t)*x.z
      +x.y 27*(μ*x.d)*(μ^2*t)^2*x.z+120*x.a*x.b*(μ^3*c)*(μ*x.d)^2- 216*x.a*x.b*(μ*x.d)^5
      +120*x.a*x.b*(μ*x.d)*(μ^2*t)^2- 4*x.a*(μ^3*c)*(μ^2*r)+14*x.a*(μ*x.d)^4*(μ*x.g)
      +32*x.a*(μ*x.d)^3*(μ^2*r)+28*x.a*(μ*x.d)^2*(μ*x.g)*(μ^2*t)- 6*x.a*(μ*x.g)*(μ^2*t)^2
      - 4*x.b*(μ^3*c)*(μ^2*s)+14*x.b*(μ*x.d)^4*(μ*x.f)+32*x.b*(μ*x.d)^3*(μ^2*s)
      +28*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)- 6*x.b*(μ*x.f)*(μ^2*t)^2+2*(μ^3*c)*(μ*x.d)*(μ*x.e)
      - 2/3*(μ^3*c)*(μ*x.f)*(μ*x.g)+1/2*(μ*x.d)^4*(μ*x.e)- 8/9*(μ*x.d)^3*(μ*x.f)*(μ*x.g)
      +3*(μ*x.d)^2*(μ*x.e)*(μ^2*t)- 2*(μ*x.d)^2*(μ*x.f)*(μ^2*r)- 2*(μ*x.d)^2*(μ*x.g)*(μ^2*s)
      - 4*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*t)- 4*(μ*x.d)*(μ^2*r)*(μ^2*s)+3/2*(μ*x.e)*(μ^2*t)^2
      - 2*(μ*x.f)*(μ^2*r)*(μ^2*t)- 2*(μ*x.g)*(μ^2*s)*(μ^2*t)
def corr7 (x : Upper.Raw K) (μ t c s r : K) := 203/512*x.y 30^3*x.y 29*(μ^3*c)*(μ*x.d)*x.z^3+539/3072*x.y 30^3*x.y 29*(μ*x.d)^4*x.z^3
      +21/128*x.y 30^3*x.y 29*(μ*x.d)^2*(μ^2*t)*x.z^3+203/1024*x.y 30^3*x.y 29*(μ^2*t)^2*x.z^3
      +35/64*x.y 30^3*x.b*(μ^3*c)*(μ*x.d)*x.z^3- 245/128*x.y 30^3*x.b*(μ*x.d)^4*x.z^3
      +35/128*x.y 30^3*x.b*(μ^2*t)^2*x.z^3+35/288*x.y 30^3*(μ*x.d)^3*(μ*x.g)*x.z^3
      +35/128*x.y 30^3*(μ*x.d)^2*(μ^2*r)*x.z^3+35/192*x.y 30^3*(μ*x.d)*(μ*x.g)*(μ^2*t)*x.z^3
      +133/64*x.y 30^2*x.y 29*x.a*(μ^3*c)*(μ*x.d)*x.z^2- 1925/384*x.y 30^2*x.y 29*x.a*(μ*x.d)^4*x.z^2
      +7/16*x.y 30^2*x.y 29*x.a*(μ*x.d)^2*(μ^2*t)*x.z^2+133/128*x.y 30^2*x.y 29*x.a*(μ^2*t)^2*x.z^2
      +175/576*x.y 30^2*x.y 29*(μ*x.d)^3*(μ*x.f)*x.z^2+105/128*x.y 30^2*x.y 29*(μ*x.d)^2*(μ^2*s)*x.z^2
      +119/192*x.y 30^2*x.y 29*(μ*x.d)*(μ*x.f)*(μ^2*t)*x.z^2
      - 27/64*x.y 30^2*x.y 27*(μ^3*c)*(μ*x.d)*x.z^3- 71/384*x.y 30^2*x.y 27*(μ*x.d)^4*x.z^3
      - 5/32*x.y 30^2*x.y 27*(μ*x.d)^2*(μ^2*t)*x.z^3- 27/128*x.y 30^2*x.y 27*(μ^2*t)^2*x.z^3
      +225/8*x.y 30^2*x.a*x.b*(μ^3*c)*(μ*x.d)*x.z^2- 1965/16*x.y 30^2*x.a*x.b*(μ*x.d)^4*x.z^2
      +15/4*x.y 30^2*x.a*x.b*(μ*x.d)^2*(μ^2*t)*x.z^2+225/16*x.y 30^2*x.a*x.b*(μ^2*t)^2*x.z^2
      +341/48*x.y 30^2*x.a*(μ*x.d)^3*(μ*x.g)*x.z^2+99/8*x.y 30^2*x.a*(μ*x.d)^2*(μ^2*r)*x.z^2
      +87/16*x.y 30^2*x.a*(μ*x.d)*(μ*x.g)*(μ^2*t)*x.z^2+341/48*x.y 30^2*x.b*(μ*x.d)^3*(μ*x.f)*x.z^2
      +99/8*x.y 30^2*x.b*(μ*x.d)^2*(μ^2*s)*x.z^2+87/16*x.y 30^2*x.b*(μ*x.d)*(μ*x.f)*(μ^2*t)*x.z^2
      +25/64*x.y 30^2*(μ^3*c)*(μ*x.e)*x.z^2+17/64*x.y 30^2*(μ*x.d)^3*(μ*x.e)*x.z^2
      - 19/48*x.y 30^2*(μ*x.d)^2*(μ*x.f)*(μ*x.g)*x.z^2+63/64*x.y 30^2*(μ*x.d)*(μ*x.e)*(μ^2*t)*x.z^2
      - 21/32*x.y 30^2*(μ*x.d)*(μ*x.f)*(μ^2*r)*x.z^2- 21/32*x.y 30^2*(μ*x.d)*(μ*x.g)*(μ^2*s)*x.z^2
      - 35/96*x.y 30^2*(μ*x.f)*(μ*x.g)*(μ^2*t)*x.z^2- 25/32*x.y 30^2*(μ^2*r)*(μ^2*s)*x.z^2
      - 21/32*x.y 30*x.y 29*x.y 28*(μ^3*c)*(μ*x.d)*x.z- 21/64*x.y 30*x.y 29*x.y 28*(μ*x.d)^4*x.z
      +7/32*x.y 30*x.y 29*x.y 28*(μ*x.d)^2*(μ^2*t)*x.z- 21/64*x.y 30*x.y 29*x.y 28*(μ^2*t)^2*x.z
      +21/8*x.y 30*x.y 29*x.a^2*(μ^3*c)*(μ*x.d)*x.z- 2303/48*x.y 30*x.y 29*x.a^2*(μ*x.d)^4*x.z
      +7/4*x.y 30*x.y 29*x.a^2*(μ*x.d)^2*(μ^2*t)*x.z+21/16*x.y 30*x.y 29*x.a^2*(μ^2*t)^2*x.z
      +553/72*x.y 30*x.y 29*x.a*(μ*x.d)^3*(μ*x.f)*x.z+49/8*x.y 30*x.y 29*x.a*(μ*x.d)^2*(μ^2*s)*x.z
      +7/6*x.y 30*x.y 29*x.a*(μ*x.d)*(μ*x.f)*(μ^2*t)*x.z- 7/24*x.y 30*x.y 29*(μ*x.d)^2*(μ*x.f)^2*x.z
      - 7/12*x.y 30*x.y 29*(μ*x.d)*(μ*x.f)*(μ^2*s)*x.z- 7/72*x.y 30*x.y 29*(μ*x.f)^2*(μ^2*t)*x.z
      - 7/4*x.y 30*x.y 28*x.b*(μ^3*c)*(μ*x.d)*x.z+49/8*x.y 30*x.y 28*x.b*(μ*x.d)^4*x.z
      - 7/8*x.y 30*x.y 28*x.b*(μ^2*t)^2*x.z- 7/18*x.y 30*x.y 28*(μ*x.d)^3*(μ*x.g)*x.z
      - 7/8*x.y 30*x.y 28*(μ*x.d)^2*(μ^2*r)*x.z- 7/12*x.y 30*x.y 28*(μ*x.d)*(μ*x.g)*(μ^2*t)*x.z
      - 9/4*x.y 30*x.y 27*x.a*(μ^3*c)*(μ*x.d)*x.z^2+127/24*x.y 30*x.y 27*x.a*(μ*x.d)^4*x.z^2
      - 1/2*x.y 30*x.y 27*x.a*(μ*x.d)^2*(μ^2*t)*x.z^2- 9/8*x.y 30*x.y 27*x.a*(μ^2*t)^2*x.z^2
      - 23/72*x.y 30*x.y 27*(μ*x.d)^3*(μ*x.f)*x.z^2- 7/8*x.y 30*x.y 27*(μ*x.d)^2*(μ^2*s)*x.z^2
      - 2/3*x.y 30*x.y 27*(μ*x.d)*(μ*x.f)*(μ^2*t)*x.z^2+3/4*x.y 30*x.y 25*(μ^3*c)*(μ*x.d)*x.z
      +3/8*x.y 30*x.y 25*(μ*x.d)^4*x.z+3/4*x.y 30*x.y 25*(μ*x.d)^2*(μ^2*t)*x.z
      +3/8*x.y 30*x.y 25*(μ^2*t)^2*x.z- 75*x.y 30*x.a^2*x.b*(μ^3*c)*(μ*x.d)*x.z
      +585/2*x.y 30*x.a^2*x.b*(μ*x.d)^4*x.z+90*x.y 30*x.a^2*x.b*(μ*x.d)^2*(μ^2*t)*x.z
      - 75/2*x.y 30*x.a^2*x.b*(μ^2*t)^2*x.z- 7*x.y 30*x.a^2*(μ*x.d)^3*(μ*x.g)*x.z
      - 57/2*x.y 30*x.a^2*(μ*x.d)^2*(μ^2*r)*x.z- 22*x.y 30*x.a^2*(μ*x.d)*(μ*x.g)*(μ^2*t)*x.z
      +8*x.y 30*x.a*x.b*(μ*x.d)^3*(μ*x.f)*x.z- 36*x.y 30*x.a*x.b*(μ*x.d)^2*(μ^2*s)*x.z
      - 37*x.y 30*x.a*x.b*(μ*x.d)*(μ*x.f)*(μ^2*t)*x.z- 3/4*x.y 30*x.a*(μ^3*c)*(μ*x.e)*x.z
      +3/4*x.y 30*x.a*(μ*x.d)^3*(μ*x.e)*x.z- 13/6*x.y 30*x.a*(μ*x.d)^2*(μ*x.f)*(μ*x.g)*x.z
      - 3/4*x.y 30*x.a*(μ*x.d)*(μ*x.e)*(μ^2*t)*x.z+1/2*x.y 30*x.a*(μ*x.d)*(μ*x.g)*(μ^2*s)*x.z
      +2*x.y 30*x.a*(μ*x.f)*(μ*x.g)*(μ^2*t)*x.z+3/2*x.y 30*x.a*(μ^2*r)*(μ^2*s)*x.z
      - 7/4*x.y 30*x.b*(μ*x.d)^2*(μ*x.f)^2*x.z- 1/2*x.y 30*x.b*(μ*x.d)*(μ*x.f)*(μ^2*s)*x.z
      +3/4*x.y 30*x.b*(μ*x.f)^2*(μ^2*t)*x.z+1/4*x.y 30*x.b*(μ^2*s)^2*x.z
      - 1/4*x.y 30*(μ*x.d)*(μ*x.e)*(μ^2*s)*x.z+1/6*x.y 30*(μ*x.d)*(μ*x.f)^2*(μ*x.g)*x.z
      - 1/4*x.y 30*(μ*x.e)*(μ*x.f)*(μ^2*t)*x.z+1/8*x.y 30*(μ*x.f)^2*(μ^2*r)*x.z
      +1/6*x.y 30*(μ*x.f)*(μ*x.g)*(μ^2*s)*x.z- 7/4*x.y 29*x.y 28*x.a*(μ^3*c)*(μ*x.d)
      +49/8*x.y 29*x.y 28*x.a*(μ*x.d)^4- 7/8*x.y 29*x.y 28*x.a*(μ^2*t)^2
      - 7/18*x.y 29*x.y 28*(μ*x.d)^3*(μ*x.f)- 7/8*x.y 29*x.y 28*(μ*x.d)^2*(μ^2*s)
      - 7/12*x.y 29*x.y 28*(μ*x.d)*(μ*x.f)*(μ^2*t)+3/4*x.y 29*x.y 26*(μ^3*c)*(μ*x.d)*x.z
      +3/8*x.y 29*x.y 26*(μ*x.d)^4*x.z+3/4*x.y 29*x.y 26*(μ*x.d)^2*(μ^2*t)*x.z
      +3/8*x.y 29*x.y 26*(μ^2*t)^2*x.z- 5*x.y 29*x.a^3*(μ^3*c)*(μ*x.d)+75/2*x.y 29*x.a^3*(μ*x.d)^4
      +10*x.y 29*x.a^3*(μ*x.d)^2*(μ^2*t)- 5/2*x.y 29*x.a^3*(μ^2*t)^2
      - 15/2*x.y 29*x.a^2*(μ*x.d)^2*(μ^2*s)- 5*x.y 29*x.a^2*(μ*x.d)*(μ*x.f)*(μ^2*t)
      - 7/12*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)^2+1/4*x.y 29*x.a*(μ*x.f)^2*(μ^2*t)+1/4*x.y 29*x.a*(μ^2*s)^2
      +1/36*x.y 29*(μ*x.d)*(μ*x.f)^3+1/24*x.y 29*(μ*x.f)^2*(μ^2*s)
      - x.y 28*x.y 27*(μ*x.d)^2*(μ^2*t)*x.z- 90*x.y 28*x.a*x.b*(μ^3*c)*(μ*x.d)
      +435*x.y 28*x.a*x.b*(μ*x.d)^4- 30*x.y 28*x.a*x.b*(μ*x.d)^2*(μ^2*t)- 45*x.y 28*x.a*x.b*(μ^2*t)^2
      - 74/3*x.y 28*x.a*(μ*x.d)^3*(μ*x.g)- 39*x.y 28*x.a*(μ*x.d)^2*(μ^2*r)
      - 18*x.y 28*x.a*(μ*x.d)*(μ*x.g)*(μ^2*t)- 74/3*x.y 28*x.b*(μ*x.d)^3*(μ*x.f)
      - 39*x.y 28*x.b*(μ*x.d)^2*(μ^2*s)- 18*x.y 28*x.b*(μ*x.d)*(μ*x.f)*(μ^2*t)- x.y 28*(μ^3*c)*(μ*x.e)
      - 1/2*x.y 28*(μ*x.d)^3*(μ*x.e)+4/3*x.y 28*(μ*x.d)^2*(μ*x.f)*(μ*x.g)
      - 3*x.y 28*(μ*x.d)*(μ*x.e)*(μ^2*t)+2*x.y 28*(μ*x.d)*(μ*x.f)*(μ^2*r)
      +2*x.y 28*(μ*x.d)*(μ*x.g)*(μ^2*s)+4/3*x.y 28*(μ*x.f)*(μ*x.g)*(μ^2*t)+2*x.y 28*(μ^2*r)*(μ^2*s)
      - 3*x.y 27*x.a^2*(μ^3*c)*(μ*x.d)*x.z+329/6*x.y 27*x.a^2*(μ*x.d)^4*x.z
      - 2*x.y 27*x.a^2*(μ*x.d)^2*(μ^2*t)*x.z- 3/2*x.y 27*x.a^2*(μ^2*t)^2*x.z
      - 79/9*x.y 27*x.a*(μ*x.d)^3*(μ*x.f)*x.z- 7*x.y 27*x.a*(μ*x.d)^2*(μ^2*s)*x.z
      - 4/3*x.y 27*x.a*(μ*x.d)*(μ*x.f)*(μ^2*t)*x.z+1/3*x.y 27*(μ*x.d)^2*(μ*x.f)^2*x.z
      +2/3*x.y 27*(μ*x.d)*(μ*x.f)*(μ^2*s)*x.z+1/9*x.y 27*(μ*x.f)^2*(μ^2*t)*x.z
      +2*x.y 26*x.b*(μ^3*c)*(μ*x.d)*x.z- 7*x.y 26*x.b*(μ*x.d)^4*x.z+x.y 26*x.b*(μ^2*t)^2*x.z
      +4/9*x.y 26*(μ*x.d)^3*(μ*x.g)*x.z+x.y 26*(μ*x.d)^2*(μ^2*r)*x.z
      +2/3*x.y 26*(μ*x.d)*(μ*x.g)*(μ^2*t)*x.z+2*x.y 25*x.a*(μ^3*c)*(μ*x.d)- 7*x.y 25*x.a*(μ*x.d)^4
      +x.y 25*x.a*(μ^2*t)^2+4/9*x.y 25*(μ*x.d)^3*(μ*x.f)+x.y 25*(μ*x.d)^2*(μ^2*s)
      +2/3*x.y 25*(μ*x.d)*(μ*x.f)*(μ^2*t)- x.y 23*(μ^3*c)*(μ*x.d)*x.z- 1/2*x.y 23*(μ*x.d)^4*x.z
      - x.y 23*(μ*x.d)^2*(μ^2*t)*x.z- 1/2*x.y 23*(μ^2*t)^2*x.z- 200*x.a^3*x.b*(μ^3*c)*(μ*x.d)
      +5060*x.a^3*x.b*(μ*x.d)^4- 100*x.a^3*x.b*(μ^2*t)^2- 436/9*x.a^3*(μ*x.d)^3*(μ*x.g)
      - 64*x.a^3*(μ*x.d)^2*(μ^2*r)- 92/3*x.a^3*(μ*x.d)*(μ*x.g)*(μ^2*t)
      - 2132/3*x.a^2*x.b*(μ*x.d)^3*(μ*x.f)- 744*x.a^2*x.b*(μ*x.d)^2*(μ^2*s)
      - 84*x.a^2*x.b*(μ*x.d)*(μ*x.f)*(μ^2*t)- 3*x.a^2*(μ^3*c)*(μ*x.e)+97*x.a^2*(μ*x.d)^3*(μ*x.e)
      - 9*x.a^2*(μ*x.d)*(μ*x.e)*(μ^2*t)- 6*x.a^2*(μ*x.d)*(μ*x.f)*(μ^2*r)
      +6*x.a^2*(μ*x.d)*(μ*x.g)*(μ^2*s)+2*x.a^2*(μ*x.f)*(μ*x.g)*(μ^2*t)+6*x.a^2*(μ^2*r)*(μ^2*s)
      +32*x.a*x.b*(μ*x.d)^2*(μ*x.f)^2+68*x.a*x.b*(μ*x.d)*(μ*x.f)*(μ^2*s)
      +16/3*x.a*x.b*(μ*x.f)^2*(μ^2*t)+12*x.a*x.b*(μ^2*s)^2- 14*x.a*(μ*x.d)^2*(μ*x.e)*(μ*x.f)
      - 12*x.a*(μ*x.d)*(μ*x.e)*(μ^2*s)- 2/9*x.a*(μ*x.d)*(μ*x.f)^2*(μ*x.g)+x.a*(μ*x.f)^2*(μ^2*r)
      - 20/27*x.b*(μ*x.d)*(μ*x.f)^3- x.b*(μ*x.f)^2*(μ^2*s)+1/2*(μ*x.d)*(μ*x.e)*(μ*x.f)^2
      +(μ*x.e)*(μ*x.f)*(μ^2*s)+4/81*(μ*x.f)^3*(μ*x.g)

theorem generic7 [CharZero K] (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 25 (raw7 Y T V W P L O t c s r) (main7 x μ t c s r) (corr7 x μ t c s r) := by
  apply (((piece7x0 l h b).add (piece7x1 h b)).add (piece7x2 h b)).adjust
  · unfold raw7 raw5 raw6 base7 Upper.c0
    ring
  · unfold main7
    ring
  unfold corr7
  ring

#print axioms generic7

theorem physical7 [CharZero K] (d : Lower Y T V W P L O t c s r) (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 25 0 (main7 x μ t c s r) (corr7 x μ t c s r) := by
  have p := generic7 l h b
  rwa [d.seventh] at p

#print axioms main7
#print axioms corr7
#print axioms physical7

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
