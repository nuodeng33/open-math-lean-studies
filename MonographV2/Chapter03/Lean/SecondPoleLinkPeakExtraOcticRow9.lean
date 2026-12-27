import SecondPoleLinkPeakExtraOcticNarrow

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}

theorem piece9x0 [CharZero K] (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 27 (- 2*L 5*c*t- L 5*s^2- 2*L 4*r*t- O 8*V 5+O 5+P 8*V 5*c+P 6*V 5*s- P 5*c- P 4*r- P 3*s+V 6*V 5*W 2*s^2
      - 2*V 6*V 5*c*s- V 4*W 1*s^2+2*V 4*c*r- V 3*W 2*s^2+2*V 3*c*s+2*V 2*r*s- 3*r*t^2)
      (40*x.b*(μ^3*c)*(μ*x.d)^3+12*x.b*(μ*x.d)^6- 2*(μ^3*c)*(μ*x.d)^2*(μ*x.g)- 4*(μ^3*c)*(μ*x.d)*(μ^2*r)
      - 2*(μ^3*c)*(μ*x.g)*(μ^2*t)- 2/3*(μ*x.d)^5*(μ*x.g)- (μ*x.d)^4*(μ^2*r)
      - 6*(μ*x.d)^2*(μ^2*r)*(μ^2*t)- 3*(μ^2*r)*(μ^2*t)^2)
      (77/128*x.y 30^2*x.y 29*(μ^3*c)*(μ*x.d)^2*x.z^2+77/384*x.y 30^2*x.y 29*(μ*x.d)^5*x.z^2
      +225/16*x.y 30^2*x.b*(μ^3*c)*(μ*x.d)^2*x.z^2+87/16*x.y 30^2*x.b*(μ*x.d)^5*x.z^2
      - 21/32*x.y 30^2*(μ^3*c)*(μ*x.d)*(μ*x.g)*x.z^2- 21/32*x.y 30^2*(μ^3*c)*(μ^2*r)*x.z^2
      - 19/64*x.y 30^2*(μ*x.d)^4*(μ*x.g)*x.z^2- 9/32*x.y 30^2*(μ*x.d)^3*(μ^2*r)*x.z^2
      - 63/32*x.y 30^2*(μ*x.d)*(μ^2*r)*(μ^2*t)*x.z^2+49/8*x.y 30*x.y 29*x.a*(μ^3*c)*(μ*x.d)^2*x.z
      - 67/24*x.y 30*x.y 29*x.a*(μ*x.d)^5*x.z- 7/12*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z
      - 31/48*x.y 30*x.y 29*(μ^3*c)*(μ^2*s)*x.z+7/32*x.y 30*x.y 29*(μ*x.d)^4*(μ*x.f)*x.z
      +1/6*x.y 30*x.y 29*(μ*x.d)^3*(μ^2*s)*x.z- 5/8*x.y 30*x.y 27*(μ^3*c)*(μ*x.d)^2*x.z^2
      - 5/24*x.y 30*x.y 27*(μ*x.d)^5*x.z^2- 15*x.y 30*x.a*x.b*(μ^3*c)*(μ*x.d)^2*x.z
      - 77*x.y 30*x.a*x.b*(μ*x.d)^5*x.z+1/2*x.y 30*x.a*(μ^3*c)*(μ*x.d)*(μ*x.g)*x.z
      +1/2*x.y 30*x.a*(μ^3*c)*(μ^2*r)*x.z+41/12*x.y 30*x.a*(μ*x.d)^4*(μ*x.g)*x.z
      +13/2*x.y 30*x.a*(μ*x.d)^3*(μ^2*r)*x.z+3/2*x.y 30*x.a*(μ*x.d)*(μ^2*r)*(μ^2*t)*x.z
      +1/2*x.y 30*x.b*(μ^3*c)*(μ^2*s)*x.z+67/12*x.y 30*x.b*(μ*x.d)^4*(μ*x.f)*x.z
      +6*x.y 30*x.b*(μ*x.d)^3*(μ^2*s)*x.z+1/4*x.y 30*(μ^3*c)*(μ*x.d)*(μ*x.e)*x.z
      +1/16*x.y 30*(μ*x.d)^4*(μ*x.e)*x.z- 1/4*x.y 30*(μ*x.d)^3*(μ*x.f)*(μ*x.g)*x.z
      - 1/2*x.y 30*(μ*x.d)^2*(μ*x.f)*(μ^2*r)*x.z- 1/4*x.y 30*(μ*x.d)^2*(μ*x.g)*(μ^2*s)*x.z
      - 1/2*x.y 30*(μ*x.d)*(μ^2*r)*(μ^2*s)*x.z- 7/8*x.y 29*x.y 28*(μ^3*c)*(μ*x.d)^2
      - 7/24*x.y 29*x.y 28*(μ*x.d)^5- 15/2*x.y 29*x.a^2*(μ^3*c)*(μ*x.d)^2+27/2*x.y 29*x.a^2*(μ*x.d)^5
      +1/2*x.y 29*x.a*(μ^3*c)*(μ^2*s)- 7/4*x.y 29*x.a*(μ*x.d)^4*(μ*x.f)
      - 4*x.y 29*x.a*(μ*x.d)^3*(μ^2*s)+1/24*x.y 29*(μ^3*c)*(μ*x.f)^2+1/18*x.y 29*(μ*x.d)^3*(μ*x.f)^2
      +1/4*x.y 29*(μ*x.d)^2*(μ*x.f)*(μ^2*s)+1/4*x.y 29*(μ*x.d)*(μ^2*s)^2
      - 45*x.y 28*x.b*(μ^3*c)*(μ*x.d)^2- 19*x.y 28*x.b*(μ*x.d)^5+2*x.y 28*(μ^3*c)*(μ*x.d)*(μ*x.g)
      +2*x.y 28*(μ^3*c)*(μ^2*r)+x.y 28*(μ*x.d)^4*(μ*x.g)+x.y 28*(μ*x.d)^3*(μ^2*r)
      +6*x.y 28*(μ*x.d)*(μ^2*r)*(μ^2*t)- 7*x.y 27*x.a*(μ^3*c)*(μ*x.d)^2*x.z
      +13/3*x.y 27*x.a*(μ*x.d)^5*x.z+2/3*x.y 27*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z
      +2/3*x.y 27*(μ^3*c)*(μ^2*s)*x.z- 1/3*x.y 27*(μ*x.d)^4*(μ*x.f)*x.z
      - 1/3*x.y 27*(μ*x.d)^3*(μ^2*s)*x.z+x.y 25*(μ^3*c)*(μ*x.d)^2+1/3*x.y 25*(μ*x.d)^5
      - 780*x.a^2*x.b*(μ^3*c)*(μ*x.d)^2+4076*x.a^2*x.b*(μ*x.d)^5+6*x.a^2*(μ^3*c)*(μ*x.d)*(μ*x.g)
      +6*x.a^2*(μ^3*c)*(μ^2*r)- 697/3*x.a^2*(μ*x.d)^4*(μ*x.g)- 194*x.a^2*(μ*x.d)^3*(μ^2*r)
      +18*x.a^2*(μ*x.d)*(μ^2*r)*(μ^2*t)+80*x.a*x.b*(μ^3*c)*(μ*x.d)*(μ*x.f)+12*x.a*x.b*(μ^3*c)*(μ^2*s)
      - 546*x.a*x.b*(μ*x.d)^4*(μ*x.f)- 496*x.a*x.b*(μ*x.d)^3*(μ^2*s)- 10*x.a*(μ^3*c)*(μ*x.d)*(μ*x.e)
      +59/2*x.a*(μ*x.d)^4*(μ*x.e)+266/9*x.a*(μ*x.d)^3*(μ*x.f)*(μ*x.g)+28*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*r)
      +34*x.a*(μ*x.d)^2*(μ*x.g)*(μ^2*s)+20*x.a*(μ*x.d)*(μ^2*r)*(μ^2*s)- 5/3*x.b*(μ^3*c)*(μ*x.f)^2
      +160/9*x.b*(μ*x.d)^3*(μ*x.f)^2+30*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*s)+6*x.b*(μ*x.d)*(μ^2*s)^2
      +2/3*(μ^3*c)*(μ*x.e)*(μ*x.f)- 7/3*(μ*x.d)^3*(μ*x.e)*(μ*x.f)- 3*(μ*x.d)^2*(μ*x.e)*(μ^2*s)
      - 8/9*(μ*x.d)^2*(μ*x.f)^2*(μ*x.g)- (μ*x.d)*(μ*x.f)^2*(μ^2*r)- 2*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*s)
      - 4/3*(μ*x.f)*(μ^2*r)*(μ^2*s)- (μ*x.g)*(μ^2*s)^2) := by
  have k0 : v 2=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 2 (by decide)
  have k1 : v 3=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 3 (by decide)
  have a1 := (lowero27 l h).add (((h.p12).mul (h.v3) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide))
  have a2 := (a1).add (((h.p14).mul (h.v3) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide))
  have a3 := (a2).add (((((h.v2).mul (h.v3) h.scale (by decide) (by decide)).cross (h.w2) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide))
  have a4 := (a3).add ((((h.v4).mul (b.c12) h.scale (by decide) (by decide)).mul (b.r11) h.scale (by decide) (by decide)).times k0)
  have a5 := (a4).add ((((h.v5).mul (b.c12) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).times k0)
  have a6 := (a5).add ((((h.v6).mul (b.r11) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).times k0)
  have a7 := (a6).sub ((((h.l7).mul (b.c12) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a8 := (a7).sub (((h.l7).mul (b.s10) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide))
  have a9 := (a8).sub ((((h.l8).mul (b.r11) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a10 := (a9).sub ((lowero24 l h).mul (h.v3) h.scale (by decide) (by decide))
  have a11 := (a10).sub ((h.p15).mul (b.c12) h.scale (by decide) (by decide))
  have a12 := (a11).sub ((h.p16).mul (b.r11) h.scale (by decide) (by decide))
  have a13 := (a12).sub ((h.p17).cross (b.s10) h.scale (by decide) (by decide))
  have a14 := (a13).sub (((((h.v2).mul (h.v3) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).times k0)
  have a15 := (a14).sub ((((h.v4).mul (h.w3) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide))
  have a16 := (a15).sub ((((h.v5).cross (h.w2) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide))
  have a17 := (a16).sub ((((b.r11).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  apply (a17).adjust
  · ring
  · ring
  ring

#print axioms piece9x0

theorem piece9x1 [CharZero K] (a : Final.Tail T V P Q) (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 27 (- L 1*t^2+L 6*V 5*W 2*t^2+2*L 6*V 5*s*t- L 5*W 0*t^2+L 4*V 5*t^2- L 4*W 1*t^2- 2*L 3*s*t
      - P 8*T 8*V 5*t+P 8*T 5*t+P 8*V 5*W 0*t+P 6*V 5*W 2*t- P 5*W 0*t+P 4*V 5*t- P 4*W 1*t- P 3*W 2*t
      - P 1*t+P 11*T 2*t+2*P 11*s*t)
      (56*x.b*(μ*x.d)^4*(μ^2*t)+36*x.b*(μ*x.d)^2*(μ^2*t)^2- 8/3*(μ*x.d)^3*(μ*x.g)*(μ^2*t)
      - 6*(μ*x.d)*(μ*x.g)*(μ^2*t)^2)
      (77/96*x.y 30^2*x.y 29*(μ*x.d)^3*(μ^2*t)*x.z^2+91/128*x.y 30^2*x.y 29*(μ*x.d)*(μ^2*t)^2*x.z^2
      +117/4*x.y 30^2*x.b*(μ*x.d)^3*(μ^2*t)*x.z^2+99/16*x.y 30^2*x.b*(μ*x.d)*(μ^2*t)^2*x.z^2
      - 21/16*x.y 30^2*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z^2- 19/32*x.y 30^2*(μ*x.g)*(μ^2*t)^2*x.z^2
      +65/4*x.y 30*x.y 29*x.a*(μ*x.d)^3*(μ^2*t)*x.z+7/4*x.y 30*x.y 29*x.a*(μ*x.d)*(μ^2*t)^2*x.z
      - 67/48*x.y 30*x.y 29*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z
      - 7/4*x.y 30*x.y 29*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z+3/64*x.y 30*x.y 29*(μ*x.f)*(μ^2*t)^2*x.z
      - 5/6*x.y 30*x.y 27*(μ*x.d)^3*(μ^2*t)*x.z^2- 3/4*x.y 30*x.y 27*(μ*x.d)*(μ^2*t)^2*x.z^2
      - 18*x.y 30*x.a*x.b*(μ*x.d)^3*(μ^2*t)*x.z- 24*x.y 30*x.a*x.b*(μ*x.d)*(μ^2*t)^2*x.z
      +4*x.y 30*x.a*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z+3/2*x.y 30*x.a*(μ*x.g)*(μ^2*t)^2*x.z
      - 1/2*x.y 30*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z+1/8*x.y 30*x.b*(μ*x.f)*(μ^2*t)^2*x.z
      +3/8*x.y 30*(μ*x.d)^2*(μ*x.e)*(μ^2*t)*x.z- 1/4*x.y 30*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*t)*x.z
      - 1/4*x.y 30*(μ*x.g)*(μ^2*s)*(μ^2*t)*x.z- 7/6*x.y 29*x.y 28*(μ*x.d)^3*(μ^2*t)
      - 7/8*x.y 29*x.y 28*(μ*x.d)*(μ^2*t)^2- 15/2*x.y 29*x.a^2*(μ*x.d)*(μ^2*t)^2
      - 7/2*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*t)+9/8*x.y 29*x.a*(μ*x.f)*(μ^2*t)^2
      +1/4*x.y 29*(μ*x.d)*(μ*x.f)^2*(μ^2*t)+1/4*x.y 29*(μ*x.f)*(μ^2*s)*(μ^2*t)
      - 92*x.y 28*x.b*(μ*x.d)^3*(μ^2*t)- 21*x.y 28*x.b*(μ*x.d)*(μ^2*t)^2
      +4*x.y 28*(μ*x.d)^2*(μ*x.g)*(μ^2*t)+2*x.y 28*(μ*x.g)*(μ^2*t)^2
      - 20*x.y 27*x.a*(μ*x.d)^3*(μ^2*t)*x.z- 2*x.y 27*x.a*(μ*x.d)*(μ^2*t)^2*x.z
      +5/3*x.y 27*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z+2*x.y 27*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z
      +4/3*x.y 25*(μ*x.d)^3*(μ^2*t)+x.y 25*(μ*x.d)*(μ^2*t)^2- 3776*x.a^2*x.b*(μ*x.d)^3*(μ^2*t)
      - 108*x.a^2*x.b*(μ*x.d)*(μ^2*t)^2+84*x.a^2*(μ*x.d)^2*(μ*x.g)*(μ^2*t)- 6*x.a^2*(μ*x.g)*(μ^2*t)^2
      +388*x.a*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)+240*x.a*x.b*(μ*x.d)*(μ^2*s)*(μ^2*t)
      +3*x.a*x.b*(μ*x.f)*(μ^2*t)^2- 51*x.a*(μ*x.d)^2*(μ*x.e)*(μ^2*t)
      - 6*x.a*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*t)- 6*x.a*(μ*x.g)*(μ^2*s)*(μ^2*t)
      - 10*x.b*(μ*x.d)*(μ*x.f)^2*(μ^2*t)- 10*x.b*(μ*x.f)*(μ^2*s)*(μ^2*t)
      +3*(μ*x.d)*(μ*x.e)*(μ*x.f)*(μ^2*t)+3*(μ*x.e)*(μ^2*s)*(μ^2*t)+2/9*(μ*x.f)^2*(μ*x.g)*(μ^2*t)) := by
  have k0 : v 2=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 2 (by decide)
  have a1 := (((((h.l6).mul (h.v3) h.scale (by decide) (by decide)).cross (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).add (((((h.l6).mul (h.v3) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a2 := (a1).add ((((h.l8).mul (h.v3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a3 := (a2).add (((h.p12).mul (h.t7) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a4 := (a3).add ((((h.p12).mul (h.v3) h.scale (by decide) (by decide)).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a5 := (a4).add ((((h.p14).mul (h.v3) h.scale (by decide) (by decide)).cross (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a6 := (a5).add (((h.p16).mul (h.v3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a7 := (a6).add (((h.p9).cross (h.t10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a8 := (a7).add ((((h.p9).cross (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a9 := (a8).sub (((h.l11).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a10 := (a9).sub ((((h.l7).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a11 := (a10).sub ((((h.l8).mul (h.w3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a12 := (a11).sub ((((h.l9).cross (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a13 := (a12).sub ((((h.p12).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a14 := (a13).sub (((h.p15).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a15 := (a14).sub (((h.p16).mul (h.w3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a16 := (a15).sub (((h.p17).cross (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a17 := (a16).sub ((tailp19 a l h).mul (b.t8) h.scale (by decide) (by decide))
  apply (a17).adjust
  · ring
  · ring
  ring

#print axioms piece9x1

theorem piece9x2 [CharZero K] (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 27 (- L 3*W 2*t^2+P 11*W 2*t^2+V 5*t^3- 2*W 1*t^3)
      (- 8*x.b*(μ^2*t)^3)
      (- 7/64*x.y 30^2*x.y 29*(μ*x.d)*(μ^2*t)^2*x.z^2- 1/64*x.y 30^2*(μ*x.g)*(μ^2*t)^2*x.z^2
      - 21/8*x.y 30*x.y 29*x.a*(μ*x.d)*(μ^2*t)^2*x.z- 1/64*x.y 30*x.y 29*(μ*x.f)*(μ^2*t)^2*x.z
      +1/8*x.y 30*x.y 27*(μ*x.d)*(μ^2*t)^2*x.z^2+15*x.y 30*x.a*x.b*(μ*x.d)*(μ^2*t)^2*x.z
      - 3/4*x.y 30*x.a*(μ*x.g)*(μ^2*t)^2*x.z- 3/8*x.y 30*x.b*(μ*x.f)*(μ^2*t)^2*x.z
      +3/16*x.y 30*(μ*x.e)*(μ^2*t)^2*x.z- 3/8*x.y 29*x.a*(μ*x.f)*(μ^2*t)^2
      +3*x.y 27*x.a*(μ*x.d)*(μ^2*t)^2*x.z+360*x.a^2*x.b*(μ*x.d)*(μ^2*t)^2- 9*x.a^2*(μ*x.g)*(μ^2*t)^2
      - 9*x.a*x.b*(μ*x.f)*(μ^2*t)^2+9/2*x.a*(μ*x.e)*(μ^2*t)^2) := by
  have k0 : v 2=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 2 (by decide)
  have a1 := ((((h.p9).cross (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).add ((((h.v3).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a2 := (a1).sub ((((h.l9).cross (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a3 := (a2).sub (((((h.w3).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  apply (a3).adjust
  · ring
  · ring
  ring

#print axioms piece9x2

def main9 (x : Upper.Raw K) (μ t c _s r : K) := 40*x.b*(μ^3*c)*(μ*x.d)^3+12*x.b*(μ*x.d)^6+56*x.b*(μ*x.d)^4*(μ^2*t)+36*x.b*(μ*x.d)^2*(μ^2*t)^2
      - 8*x.b*(μ^2*t)^3- 2*(μ^3*c)*(μ*x.d)^2*(μ*x.g)- 4*(μ^3*c)*(μ*x.d)*(μ^2*r)
      - 2*(μ^3*c)*(μ*x.g)*(μ^2*t)- 2/3*(μ*x.d)^5*(μ*x.g)- (μ*x.d)^4*(μ^2*r)
      - 8/3*(μ*x.d)^3*(μ*x.g)*(μ^2*t)- 6*(μ*x.d)^2*(μ^2*r)*(μ^2*t)- 6*(μ*x.d)*(μ*x.g)*(μ^2*t)^2
      - 3*(μ^2*r)*(μ^2*t)^2
def corr9 (x : Upper.Raw K) (μ t c s r : K) := 77/128*x.y 30^2*x.y 29*(μ^3*c)*(μ*x.d)^2*x.z^2+77/384*x.y 30^2*x.y 29*(μ*x.d)^5*x.z^2
      +77/96*x.y 30^2*x.y 29*(μ*x.d)^3*(μ^2*t)*x.z^2+77/128*x.y 30^2*x.y 29*(μ*x.d)*(μ^2*t)^2*x.z^2
      +225/16*x.y 30^2*x.b*(μ^3*c)*(μ*x.d)^2*x.z^2+87/16*x.y 30^2*x.b*(μ*x.d)^5*x.z^2
      +117/4*x.y 30^2*x.b*(μ*x.d)^3*(μ^2*t)*x.z^2+99/16*x.y 30^2*x.b*(μ*x.d)*(μ^2*t)^2*x.z^2
      - 21/32*x.y 30^2*(μ^3*c)*(μ*x.d)*(μ*x.g)*x.z^2- 21/32*x.y 30^2*(μ^3*c)*(μ^2*r)*x.z^2
      - 19/64*x.y 30^2*(μ*x.d)^4*(μ*x.g)*x.z^2- 9/32*x.y 30^2*(μ*x.d)^3*(μ^2*r)*x.z^2
      - 21/16*x.y 30^2*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z^2- 63/32*x.y 30^2*(μ*x.d)*(μ^2*r)*(μ^2*t)*x.z^2
      - 39/64*x.y 30^2*(μ*x.g)*(μ^2*t)^2*x.z^2+49/8*x.y 30*x.y 29*x.a*(μ^3*c)*(μ*x.d)^2*x.z
      - 67/24*x.y 30*x.y 29*x.a*(μ*x.d)^5*x.z+65/4*x.y 30*x.y 29*x.a*(μ*x.d)^3*(μ^2*t)*x.z
      - 7/8*x.y 30*x.y 29*x.a*(μ*x.d)*(μ^2*t)^2*x.z- 7/12*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z
      - 31/48*x.y 30*x.y 29*(μ^3*c)*(μ^2*s)*x.z+7/32*x.y 30*x.y 29*(μ*x.d)^4*(μ*x.f)*x.z
      +1/6*x.y 30*x.y 29*(μ*x.d)^3*(μ^2*s)*x.z- 67/48*x.y 30*x.y 29*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z
      - 7/4*x.y 30*x.y 29*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z+1/32*x.y 30*x.y 29*(μ*x.f)*(μ^2*t)^2*x.z
      - 5/8*x.y 30*x.y 27*(μ^3*c)*(μ*x.d)^2*x.z^2- 5/24*x.y 30*x.y 27*(μ*x.d)^5*x.z^2
      - 5/6*x.y 30*x.y 27*(μ*x.d)^3*(μ^2*t)*x.z^2- 5/8*x.y 30*x.y 27*(μ*x.d)*(μ^2*t)^2*x.z^2
      - 15*x.y 30*x.a*x.b*(μ^3*c)*(μ*x.d)^2*x.z- 77*x.y 30*x.a*x.b*(μ*x.d)^5*x.z
      - 18*x.y 30*x.a*x.b*(μ*x.d)^3*(μ^2*t)*x.z- 9*x.y 30*x.a*x.b*(μ*x.d)*(μ^2*t)^2*x.z
      +1/2*x.y 30*x.a*(μ^3*c)*(μ*x.d)*(μ*x.g)*x.z+1/2*x.y 30*x.a*(μ^3*c)*(μ^2*r)*x.z
      +41/12*x.y 30*x.a*(μ*x.d)^4*(μ*x.g)*x.z+13/2*x.y 30*x.a*(μ*x.d)^3*(μ^2*r)*x.z
      +4*x.y 30*x.a*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z+3/2*x.y 30*x.a*(μ*x.d)*(μ^2*r)*(μ^2*t)*x.z
      +3/4*x.y 30*x.a*(μ*x.g)*(μ^2*t)^2*x.z+1/2*x.y 30*x.b*(μ^3*c)*(μ^2*s)*x.z
      +67/12*x.y 30*x.b*(μ*x.d)^4*(μ*x.f)*x.z+6*x.y 30*x.b*(μ*x.d)^3*(μ^2*s)*x.z
      - 1/2*x.y 30*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z- 1/4*x.y 30*x.b*(μ*x.f)*(μ^2*t)^2*x.z
      +1/4*x.y 30*(μ^3*c)*(μ*x.d)*(μ*x.e)*x.z+1/16*x.y 30*(μ*x.d)^4*(μ*x.e)*x.z
      - 1/4*x.y 30*(μ*x.d)^3*(μ*x.f)*(μ*x.g)*x.z+3/8*x.y 30*(μ*x.d)^2*(μ*x.e)*(μ^2*t)*x.z
      - 1/2*x.y 30*(μ*x.d)^2*(μ*x.f)*(μ^2*r)*x.z- 1/4*x.y 30*(μ*x.d)^2*(μ*x.g)*(μ^2*s)*x.z
      - 1/4*x.y 30*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*t)*x.z- 1/2*x.y 30*(μ*x.d)*(μ^2*r)*(μ^2*s)*x.z
      +3/16*x.y 30*(μ*x.e)*(μ^2*t)^2*x.z- 1/4*x.y 30*(μ*x.g)*(μ^2*s)*(μ^2*t)*x.z
      - 7/8*x.y 29*x.y 28*(μ^3*c)*(μ*x.d)^2- 7/24*x.y 29*x.y 28*(μ*x.d)^5
      - 7/6*x.y 29*x.y 28*(μ*x.d)^3*(μ^2*t)- 7/8*x.y 29*x.y 28*(μ*x.d)*(μ^2*t)^2
      - 15/2*x.y 29*x.a^2*(μ^3*c)*(μ*x.d)^2+27/2*x.y 29*x.a^2*(μ*x.d)^5
      - 15/2*x.y 29*x.a^2*(μ*x.d)*(μ^2*t)^2+1/2*x.y 29*x.a*(μ^3*c)*(μ^2*s)
      - 7/4*x.y 29*x.a*(μ*x.d)^4*(μ*x.f)- 4*x.y 29*x.a*(μ*x.d)^3*(μ^2*s)
      - 7/2*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*t)+3/4*x.y 29*x.a*(μ*x.f)*(μ^2*t)^2
      +1/24*x.y 29*(μ^3*c)*(μ*x.f)^2+1/18*x.y 29*(μ*x.d)^3*(μ*x.f)^2
      +1/4*x.y 29*(μ*x.d)^2*(μ*x.f)*(μ^2*s)+1/4*x.y 29*(μ*x.d)*(μ*x.f)^2*(μ^2*t)
      +1/4*x.y 29*(μ*x.d)*(μ^2*s)^2+1/4*x.y 29*(μ*x.f)*(μ^2*s)*(μ^2*t)
      - 45*x.y 28*x.b*(μ^3*c)*(μ*x.d)^2- 19*x.y 28*x.b*(μ*x.d)^5- 92*x.y 28*x.b*(μ*x.d)^3*(μ^2*t)
      - 21*x.y 28*x.b*(μ*x.d)*(μ^2*t)^2+2*x.y 28*(μ^3*c)*(μ*x.d)*(μ*x.g)+2*x.y 28*(μ^3*c)*(μ^2*r)
      +x.y 28*(μ*x.d)^4*(μ*x.g)+x.y 28*(μ*x.d)^3*(μ^2*r)+4*x.y 28*(μ*x.d)^2*(μ*x.g)*(μ^2*t)
      +6*x.y 28*(μ*x.d)*(μ^2*r)*(μ^2*t)+2*x.y 28*(μ*x.g)*(μ^2*t)^2- 7*x.y 27*x.a*(μ^3*c)*(μ*x.d)^2*x.z
      +13/3*x.y 27*x.a*(μ*x.d)^5*x.z- 20*x.y 27*x.a*(μ*x.d)^3*(μ^2*t)*x.z
      +x.y 27*x.a*(μ*x.d)*(μ^2*t)^2*x.z+2/3*x.y 27*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z
      +2/3*x.y 27*(μ^3*c)*(μ^2*s)*x.z- 1/3*x.y 27*(μ*x.d)^4*(μ*x.f)*x.z
      - 1/3*x.y 27*(μ*x.d)^3*(μ^2*s)*x.z+5/3*x.y 27*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z
      +2*x.y 27*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z+x.y 25*(μ^3*c)*(μ*x.d)^2+1/3*x.y 25*(μ*x.d)^5
      +4/3*x.y 25*(μ*x.d)^3*(μ^2*t)+x.y 25*(μ*x.d)*(μ^2*t)^2- 780*x.a^2*x.b*(μ^3*c)*(μ*x.d)^2
      +4076*x.a^2*x.b*(μ*x.d)^5- 3776*x.a^2*x.b*(μ*x.d)^3*(μ^2*t)+252*x.a^2*x.b*(μ*x.d)*(μ^2*t)^2
      +6*x.a^2*(μ^3*c)*(μ*x.d)*(μ*x.g)+6*x.a^2*(μ^3*c)*(μ^2*r)- 697/3*x.a^2*(μ*x.d)^4*(μ*x.g)
      - 194*x.a^2*(μ*x.d)^3*(μ^2*r)+84*x.a^2*(μ*x.d)^2*(μ*x.g)*(μ^2*t)
      +18*x.a^2*(μ*x.d)*(μ^2*r)*(μ^2*t)- 15*x.a^2*(μ*x.g)*(μ^2*t)^2+80*x.a*x.b*(μ^3*c)*(μ*x.d)*(μ*x.f)
      +12*x.a*x.b*(μ^3*c)*(μ^2*s)- 546*x.a*x.b*(μ*x.d)^4*(μ*x.f)- 496*x.a*x.b*(μ*x.d)^3*(μ^2*s)
      +388*x.a*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)+240*x.a*x.b*(μ*x.d)*(μ^2*s)*(μ^2*t)
      - 6*x.a*x.b*(μ*x.f)*(μ^2*t)^2- 10*x.a*(μ^3*c)*(μ*x.d)*(μ*x.e)+59/2*x.a*(μ*x.d)^4*(μ*x.e)
      +266/9*x.a*(μ*x.d)^3*(μ*x.f)*(μ*x.g)- 51*x.a*(μ*x.d)^2*(μ*x.e)*(μ^2*t)
      +28*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*r)+34*x.a*(μ*x.d)^2*(μ*x.g)*(μ^2*s)
      - 6*x.a*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*t)+20*x.a*(μ*x.d)*(μ^2*r)*(μ^2*s)+9/2*x.a*(μ*x.e)*(μ^2*t)^2
      - 6*x.a*(μ*x.g)*(μ^2*s)*(μ^2*t)- 5/3*x.b*(μ^3*c)*(μ*x.f)^2+160/9*x.b*(μ*x.d)^3*(μ*x.f)^2
      +30*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*s)- 10*x.b*(μ*x.d)*(μ*x.f)^2*(μ^2*t)+6*x.b*(μ*x.d)*(μ^2*s)^2
      - 10*x.b*(μ*x.f)*(μ^2*s)*(μ^2*t)+2/3*(μ^3*c)*(μ*x.e)*(μ*x.f)- 7/3*(μ*x.d)^3*(μ*x.e)*(μ*x.f)
      - 3*(μ*x.d)^2*(μ*x.e)*(μ^2*s)- 8/9*(μ*x.d)^2*(μ*x.f)^2*(μ*x.g)+3*(μ*x.d)*(μ*x.e)*(μ*x.f)*(μ^2*t)
      - (μ*x.d)*(μ*x.f)^2*(μ^2*r)- 2*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*s)+3*(μ*x.e)*(μ^2*s)*(μ^2*t)
      +2/9*(μ*x.f)^2*(μ*x.g)*(μ^2*t)- 4/3*(μ*x.f)*(μ^2*r)*(μ^2*s)- (μ*x.g)*(μ^2*s)^2

theorem generic9 [CharZero K] (a : Final.Tail T V P Q) (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 27 (Final.row5 T V W P L O t c s r) (main9 x μ t c s r) (corr9 x μ t c s r) := by
  apply (((piece9x0 l h b).add (piece9x1 a l h b)).add (piece9x2 h b)).adjust
  · unfold Final.row5
    unfold Final.termO5 Final.termT5 Final.termD5 Final.termC5 Final.termU5 Final.termV5 Final.termS5 Final.termR5 Final.termM5 Final.termN5 Final.termZ5 Final.termB5 Final.termL5 Final.termG5
    ring
  · unfold main9
    ring
  unfold corr9
  ring

#print axioms generic9

theorem physical9 [CharZero K] (d : Lower Y T V W P L O t c s r) (a : Final.Tail T V P Q) (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 27 0 (main9 x μ t c s r) (corr9 x μ t c s r) := by
  have p := generic9 a l h b
  rwa [d.ninth] at p

#print axioms main9
#print axioms corr9
#print axioms physical9

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
