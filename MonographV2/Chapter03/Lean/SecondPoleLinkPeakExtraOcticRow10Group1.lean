import SecondPoleLinkPeakExtraOcticNarrow

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}

theorem piece10x0 [CharZero K] (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 29 (3/4*O 8*V 6*V 5+1/4*O 8*V 6*W 1+1/4*O 8*V 5*W 2- O 8*V 3- 3/8*O 6*V 5- 1/4*O 6*W 1- 3/8*O 5*V 6
      - 1/4*O 5*W 2+O 3- 3/4*P 8*V 6*V 5*c- 1/4*P 8*V 6*W 1*c- 1/4*P 8*V 5*W 2*c+P 8*V 3*c
      +3/8*P 6*V 5*c+1/4*P 6*W 1*c+3/8*P 5*V 6*c+1/4*P 5*W 2*c- P 3*c)
      (35/24*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)^3*x.z+7/24*x.y 30*x.y 29*(μ*x.d)^6*x.z
      - 5/3*x.y 27*(μ^3*c)*(μ*x.d)^3*x.z- 1/3*x.y 27*(μ*x.d)^6*x.z- 600*x.a*x.b*(μ^3*c)*(μ*x.d)^3
      +512*x.a*x.b*(μ*x.d)^6+34*x.a*(μ^3*c)*(μ*x.d)^2*(μ*x.g)- 42*x.a*(μ*x.d)^5*(μ*x.g)
      +34*x.b*(μ^3*c)*(μ*x.d)^2*(μ*x.f)- 42*x.b*(μ*x.d)^5*(μ*x.f)- 3*(μ^3*c)*(μ*x.d)^2*(μ*x.e)
      - 2*(μ^3*c)*(μ*x.d)*(μ*x.f)*(μ*x.g)- 1/2*(μ*x.d)^5*(μ*x.e)+10/3*(μ*x.d)^4*(μ*x.f)*(μ*x.g))
      (- 203/256*x.y 30^3*x.y 29*(μ^3*c)*(μ*x.d)^2*x.z^3- 217/1024*x.y 30^3*x.y 29*(μ*x.d)^5*x.z^3
      - 315/128*x.y 30^3*x.b*(μ^3*c)*(μ*x.d)^2*x.z^3+37/32*x.y 30^3*x.b*(μ*x.d)^5*x.z^3
      +35/192*x.y 30^3*(μ^3*c)*(μ*x.d)*(μ*x.g)*x.z^3- 49/512*x.y 30^3*(μ*x.d)^4*(μ*x.g)*x.z^3
      - 1141/128*x.y 30^2*x.y 29*x.a*(μ^3*c)*(μ*x.d)^2*x.z^2+1/12*x.y 30^2*x.y 29*x.a*(μ*x.d)^5*x.z^2
      +119/192*x.y 30^2*x.y 29*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z^2
      - 175/4608*x.y 30^2*x.y 29*(μ*x.d)^4*(μ*x.f)*x.z^2+27/32*x.y 30^2*x.y 27*(μ^3*c)*(μ*x.d)^2*x.z^3
      +29/128*x.y 30^2*x.y 27*(μ*x.d)^5*x.z^3- 1575/8*x.y 30^2*x.a*x.b*(μ^3*c)*(μ*x.d)^2*x.z^2
      +5727/16*x.y 30^2*x.a*x.b*(μ*x.d)^5*x.z^2+237/32*x.y 30^2*x.a*(μ^3*c)*(μ*x.d)*(μ*x.g)*x.z^2
      - 789/32*x.y 30^2*x.a*(μ*x.d)^4*(μ*x.g)*x.z^2+237/32*x.y 30^2*x.b*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z^2
      - 789/32*x.y 30^2*x.b*(μ*x.d)^4*(μ*x.f)*x.z^2- 21/32*x.y 30^2*(μ^3*c)*(μ*x.d)*(μ*x.e)*x.z^2
      - 3/16*x.y 30^2*(μ^3*c)*(μ*x.f)*(μ*x.g)*x.z^2- 9/64*x.y 30^2*(μ*x.d)^4*(μ*x.e)*x.z^2
      +13/8*x.y 30^2*(μ*x.d)^3*(μ*x.f)*(μ*x.g)*x.z^2+21/16*x.y 30*x.y 29*x.y 28*(μ^3*c)*(μ*x.d)^2*x.z
      +21/64*x.y 30*x.y 29*x.y 28*(μ*x.d)^5*x.z- 175/8*x.y 30*x.y 29*x.a^2*(μ^3*c)*(μ*x.d)^2*x.z
      +287/16*x.y 30*x.y 29*x.a^2*(μ*x.d)^5*x.z+35/12*x.y 30*x.y 29*x.a*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z
      - 343/72*x.y 30*x.y 29*x.a*(μ*x.d)^4*(μ*x.f)*x.z- 7/72*x.y 30*x.y 29*(μ^3*c)*(μ*x.f)^2*x.z
      +7/27*x.y 30*x.y 29*(μ*x.d)^3*(μ*x.f)^2*x.z+63/8*x.y 30*x.y 28*x.b*(μ^3*c)*(μ*x.d)^2*x.z
      - 7/2*x.y 30*x.y 28*x.b*(μ*x.d)^5*x.z- 7/12*x.y 30*x.y 28*(μ^3*c)*(μ*x.d)*(μ*x.g)*x.z
      +7/24*x.y 30*x.y 28*(μ*x.d)^4*(μ*x.g)*x.z+77/8*x.y 30*x.y 27*x.a*(μ^3*c)*(μ*x.d)^2*x.z^2
      +1/12*x.y 30*x.y 27*x.a*(μ*x.d)^5*x.z^2- 2/3*x.y 30*x.y 27*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z^2
      +1/36*x.y 30*x.y 27*(μ*x.d)^4*(μ*x.f)*x.z^2- 3/2*x.y 30*x.y 25*(μ^3*c)*(μ*x.d)^2*x.z
      - 3/8*x.y 30*x.y 25*(μ*x.d)^5*x.z+1305/2*x.y 30*x.a^2*x.b*(μ^3*c)*(μ*x.d)^2*x.z
      - 1379*x.y 30*x.a^2*x.b*(μ*x.d)^5*x.z- 47/2*x.y 30*x.a^2*(μ^3*c)*(μ*x.d)*(μ*x.g)*x.z
      +759/8*x.y 30*x.a^2*(μ*x.d)^4*(μ*x.g)*x.z- 77/2*x.y 30*x.a*x.b*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z
      +1639/12*x.y 30*x.a*x.b*(μ*x.d)^4*(μ*x.f)*x.z+13/4*x.y 30*x.a*(μ^3*c)*(μ*x.d)*(μ*x.e)*x.z
      +x.y 30*x.a*(μ^3*c)*(μ*x.f)*(μ*x.g)*x.z- 41/16*x.y 30*x.a*(μ*x.d)^4*(μ*x.e)*x.z
      - 101/12*x.y 30*x.a*(μ*x.d)^3*(μ*x.f)*(μ*x.g)*x.z+3/8*x.y 30*x.b*(μ^3*c)*(μ*x.f)^2*x.z
      - 11/4*x.y 30*x.b*(μ*x.d)^3*(μ*x.f)^2*x.z- 1/6*x.y 30*(μ^3*c)*(μ*x.e)*(μ*x.f)*x.z
      +5/24*x.y 30*(μ*x.d)^3*(μ*x.e)*(μ*x.f)*x.z+1/8*x.y 30*(μ*x.d)^2*(μ*x.f)^2*(μ*x.g)*x.z
      +63/8*x.y 29*x.y 28*x.a*(μ^3*c)*(μ*x.d)^2- 7/2*x.y 29*x.y 28*x.a*(μ*x.d)^5
      - 7/12*x.y 29*x.y 28*(μ^3*c)*(μ*x.d)*(μ*x.f)+7/24*x.y 29*x.y 28*(μ*x.d)^4*(μ*x.f)
      - 3/2*x.y 29*x.y 26*(μ^3*c)*(μ*x.d)^2*x.z- 3/8*x.y 29*x.y 26*(μ*x.d)^5*x.z
      +95/2*x.y 29*x.a^3*(μ^3*c)*(μ*x.d)^2- 215*x.y 29*x.a^3*(μ*x.d)^5
      - 5*x.y 29*x.a^2*(μ^3*c)*(μ*x.d)*(μ*x.f)+319/8*x.y 29*x.a^2*(μ*x.d)^4*(μ*x.f)
      +1/8*x.y 29*x.a*(μ^3*c)*(μ*x.f)^2- 7/3*x.y 29*x.a*(μ*x.d)^3*(μ*x.f)^2
      +1/24*x.y 29*(μ*x.d)^2*(μ*x.f)^3+630*x.y 28*x.a*x.b*(μ^3*c)*(μ*x.d)^2
      - 1133*x.y 28*x.a*x.b*(μ*x.d)^5- 24*x.y 28*x.a*(μ^3*c)*(μ*x.d)*(μ*x.g)
      +78*x.y 28*x.a*(μ*x.d)^4*(μ*x.g)- 24*x.y 28*x.b*(μ^3*c)*(μ*x.d)*(μ*x.f)
      +78*x.y 28*x.b*(μ*x.d)^4*(μ*x.f)+2*x.y 28*(μ^3*c)*(μ*x.d)*(μ*x.e)
      +2/3*x.y 28*(μ^3*c)*(μ*x.f)*(μ*x.g)+1/2*x.y 28*(μ*x.d)^4*(μ*x.e)
      - 46/9*x.y 28*(μ*x.d)^3*(μ*x.f)*(μ*x.g)+25*x.y 27*x.a^2*(μ^3*c)*(μ*x.d)^2*x.z
      - 41/2*x.y 27*x.a^2*(μ*x.d)^5*x.z- 10/3*x.y 27*x.a*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z
      +49/9*x.y 27*x.a*(μ*x.d)^4*(μ*x.f)*x.z+1/9*x.y 27*(μ^3*c)*(μ*x.f)^2*x.z
      - 8/27*x.y 27*(μ*x.d)^3*(μ*x.f)^2*x.z- 9*x.y 26*x.b*(μ^3*c)*(μ*x.d)^2*x.z
      +4*x.y 26*x.b*(μ*x.d)^5*x.z+2/3*x.y 26*(μ^3*c)*(μ*x.d)*(μ*x.g)*x.z
      - 1/3*x.y 26*(μ*x.d)^4*(μ*x.g)*x.z- 9*x.y 25*x.a*(μ^3*c)*(μ*x.d)^2+4*x.y 25*x.a*(μ*x.d)^5
      +2/3*x.y 25*(μ^3*c)*(μ*x.d)*(μ*x.f)- 1/3*x.y 25*(μ*x.d)^4*(μ*x.f)+2*x.y 23*(μ^3*c)*(μ*x.d)^2*x.z
      +1/2*x.y 23*(μ*x.d)^5*x.z+2880*x.a^3*x.b*(μ^3*c)*(μ*x.d)^2- 11668*x.a^3*x.b*(μ*x.d)^5
      - 146/3*x.a^3*(μ^3*c)*(μ*x.d)*(μ*x.g)+1420/3*x.a^3*(μ*x.d)^4*(μ*x.g)
      - 342*x.a^2*x.b*(μ^3*c)*(μ*x.d)*(μ*x.f)+5632/3*x.a^2*x.b*(μ*x.d)^4*(μ*x.f)
      +24*x.a^2*(μ^3*c)*(μ*x.d)*(μ*x.e)+4*x.a^2*(μ^3*c)*(μ*x.f)*(μ*x.g)- 65/2*x.a^2*(μ*x.d)^4*(μ*x.e)
      - 50*x.a^2*(μ*x.d)^3*(μ*x.f)*(μ*x.g)+28/3*x.a*x.b*(μ^3*c)*(μ*x.f)^2
      - 650/9*x.a*x.b*(μ*x.d)^3*(μ*x.f)^2- 2*x.a*(μ^3*c)*(μ*x.e)*(μ*x.f)
      +14/3*x.a*(μ*x.d)^3*(μ*x.e)*(μ*x.f)- x.a*(μ*x.d)^2*(μ*x.f)^2*(μ*x.g)
      - 1/9*x.b*(μ*x.d)^2*(μ*x.f)^3- 1/6*(μ*x.d)^2*(μ*x.e)*(μ*x.f)^2+4/27*(μ*x.d)*(μ*x.f)^3*(μ*x.g)) := by
  have k0 : v (3/4:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 4 (by decide) (by decide)
  have k1 : v (1/4:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 4 (by decide) (by decide)
  have k2 : v (3/8:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 8 (by decide) (by decide)
  have a1 := ((((lowero24 l h).mul (h.v2) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).times k0).add ((((lowero24 l h).mul (h.v2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).times k1)
  have a2 := (a1).add ((((lowero24 l h).mul (h.v3) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).times k1)
  have a3 := (a2).add (lowero29 l h)
  have a4 := (a3).add (((h.p12).mul (h.v5) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide))
  have a5 := (a4).add ((((h.p14).mul (h.v3) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).times k2)
  have a6 := (a5).add ((((h.p14).mul (h.w3) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).times k1)
  have a7 := (a6).add ((((h.p15).mul (h.v2) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).times k2)
  have a8 := (a7).add ((((h.p15).mul (h.w2) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).times k1)
  have a9 := (a8).sub ((lowero24 l h).mul (h.v5) h.scale (by decide) (by decide))
  have a10 := (a9).sub (((lowero26 l h).mul (h.v3) h.scale (by decide) (by decide)).times k2)
  have a11 := (a10).sub (((lowero26 l h).mul (h.w3) h.scale (by decide) (by decide)).times k1)
  have a12 := (a11).sub (((lowero27 l h).mul (h.v2) h.scale (by decide) (by decide)).times k2)
  have a13 := (a12).sub (((lowero27 l h).mul (h.w2) h.scale (by decide) (by decide)).times k1)
  have a14 := (a13).sub (((((h.p12).mul (h.v2) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).times k0)
  have a15 := (a14).sub (((((h.p12).mul (h.v2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).times k1)
  have a16 := (a15).sub (((((h.p12).mul (h.v3) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).times k1)
  have a17 := (a16).sub ((h.p17).mul (b.c12) h.scale (by decide) (by decide))
  apply (a17).adjust
  · ring
  · ring
  ring

#print axioms piece10x0

theorem piece10x1 [CharZero K] (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 29 (3/4*L 6*V 5*c*t+1/2*L 6*W 1*c*t+3/4*L 5*V 6*c*t+1/2*L 5*W 2*c*t- 2*L 3*c*t+3/8*P 4*V 6*r+P 11*c*t
      +3/2*V 6^2*V 5*c*s+1/2*V 6^2*W 1*c*s+1/2*V 6*V 5*W 2*c*s- 3/4*V 6*V 4*c*r- 11/4*V 6*V 3*c*s
      - 3/4*V 5*V 4*c*s- 1/2*V 4*W 2*c*r- 1/2*V 4*W 1*c*s- 1/2*V 3*W 2*c*s+2*V 2*c*r+2*V 1*c*s)
      (- 7/4*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)*(μ^2*t)*x.z+3/32*x.y 30*(μ*x.d)^4*(μ^2*r)*x.z
      +2*x.y 27*(μ^3*c)*(μ*x.d)*(μ^2*t)*x.z+240*x.a*x.b*(μ^3*c)*(μ*x.d)*(μ^2*t)
      +20*x.a*(μ^3*c)*(μ*x.d)*(μ^2*r)- 6*x.a*(μ^3*c)*(μ*x.g)*(μ^2*t)- 3/4*x.a*(μ*x.d)^4*(μ^2*r)
      +20*x.b*(μ^3*c)*(μ*x.d)*(μ^2*s)- 6*x.b*(μ^3*c)*(μ*x.f)*(μ^2*t)+2*(μ^3*c)*(μ*x.e)*(μ^2*t)
      - 4/3*(μ^3*c)*(μ*x.f)*(μ^2*r)- 4/3*(μ^3*c)*(μ*x.g)*(μ^2*s))
      (203/512*x.y 30^3*x.y 29*(μ^3*c)*(μ^2*t)*x.z^3+35/64*x.y 30^3*x.b*(μ^3*c)*(μ^2*t)*x.z^3
      +137/768*x.y 30^3*(μ^3*c)*(μ^2*r)*x.z^3+27/1024*x.y 30^3*(μ*x.d)^3*(μ^2*r)*x.z^3
      +133/64*x.y 30^2*x.y 29*x.a*(μ^3*c)*(μ^2*t)*x.z^2+535/768*x.y 30^2*x.y 29*(μ^3*c)*(μ^2*s)*x.z^2
      - 27/64*x.y 30^2*x.y 27*(μ^3*c)*(μ^2*t)*x.z^3+225/8*x.y 30^2*x.a*x.b*(μ^3*c)*(μ^2*t)*x.z^2
      +21/8*x.y 30^2*x.a*(μ^3*c)*(μ^2*r)*x.z^2- 105/128*x.y 30^2*x.a*(μ*x.d)^3*(μ^2*r)*x.z^2
      +21/8*x.y 30^2*x.b*(μ^3*c)*(μ^2*s)*x.z^2+3/64*x.y 30^2*(μ*x.d)^2*(μ*x.f)*(μ^2*r)*x.z^2
      - 21/32*x.y 30*x.y 29*x.y 28*(μ^3*c)*(μ^2*t)*x.z+21/8*x.y 30*x.y 29*x.a^2*(μ^3*c)*(μ^2*t)*x.z
      - 7/4*x.y 30*x.y 28*x.b*(μ^3*c)*(μ^2*t)*x.z- 7/12*x.y 30*x.y 28*(μ^3*c)*(μ^2*r)*x.z
      - 3/32*x.y 30*x.y 28*(μ*x.d)^3*(μ^2*r)*x.z- 9/4*x.y 30*x.y 27*x.a*(μ^3*c)*(μ^2*t)*x.z^2
      - 3/4*x.y 30*x.y 27*(μ^3*c)*(μ^2*s)*x.z^2+3/4*x.y 30*x.y 25*(μ^3*c)*(μ^2*t)*x.z
      - 75*x.y 30*x.a^2*x.b*(μ^3*c)*(μ^2*t)*x.z- 25/4*x.y 30*x.a^2*(μ^3*c)*(μ^2*r)*x.z
      +369/16*x.y 30*x.a^2*(μ*x.d)^3*(μ^2*r)*x.z- 25/2*x.y 30*x.a*x.b*(μ^3*c)*(μ^2*s)*x.z
      - 3*x.y 30*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*r)*x.z+3/32*x.y 30*(μ*x.d)*(μ*x.f)^2*(μ^2*r)*x.z
      - 7/4*x.y 29*x.y 28*x.a*(μ^3*c)*(μ^2*t)- 7/12*x.y 29*x.y 28*(μ^3*c)*(μ^2*s)
      +3/4*x.y 29*x.y 26*(μ^3*c)*(μ^2*t)*x.z- 5*x.y 29*x.a^3*(μ^3*c)*(μ^2*t)
      - 5/4*x.y 29*x.a^2*(μ^3*c)*(μ^2*s)- 90*x.y 28*x.a*x.b*(μ^3*c)*(μ^2*t)
      - 8*x.y 28*x.a*(μ^3*c)*(μ^2*r)+3/4*x.y 28*x.a*(μ*x.d)^3*(μ^2*r)- 8*x.y 28*x.b*(μ^3*c)*(μ^2*s)
      - 3*x.y 27*x.a^2*(μ^3*c)*(μ^2*t)*x.z+2*x.y 26*x.b*(μ^3*c)*(μ^2*t)*x.z
      +2/3*x.y 26*(μ^3*c)*(μ^2*r)*x.z+2*x.y 25*x.a*(μ^3*c)*(μ^2*t)+2/3*x.y 25*(μ^3*c)*(μ^2*s)
      - x.y 23*(μ^3*c)*(μ^2*t)*x.z- 200*x.a^3*x.b*(μ^3*c)*(μ^2*t)- 20/3*x.a^3*(μ^3*c)*(μ^2*r)
      - 291/2*x.a^3*(μ*x.d)^3*(μ^2*r)- 20*x.a^2*x.b*(μ^3*c)*(μ^2*s)+21*x.a^2*(μ*x.d)^2*(μ*x.f)*(μ^2*r)
      - 3/4*x.a*(μ*x.d)*(μ*x.f)^2*(μ^2*r)) := by
  have k0 : v (3/4:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 4 (by decide) (by decide)
  have k1 : v (1/2:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 2 (by decide) (by decide)
  have k2 : v (3/8:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 8 (by decide) (by decide)
  have k3 : v (3/2:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 2 (by decide) (by decide)
  have k4 : v 2=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 2 (by decide)
  have k5 : v (11/4:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 11 4 (by decide) (by decide)
  have a1 := (((((h.l6).mul (h.v3) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0).add (((((h.l6).mul (h.w3) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a2 := (a1).add (((((h.l7).mul (h.v2) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a3 := (a2).add (((((h.l7).mul (h.w2) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a4 := (a3).add ((((h.p16).mul (h.v2) h.scale (by decide) (by decide)).mul (b.r11) h.scale (by decide) (by decide)).times k2)
  have a5 := (a4).add (((h.p9).mul (b.c12) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a6 := (a5).add ((((((h.v2).cross (h.v2) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k3)
  have a7 := (a6).add ((((((h.v2).cross (h.v2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k1)
  have a8 := (a7).add ((((((h.v2).mul (h.v3) h.scale (by decide) (by decide)).cross (h.w2) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k1)
  have a9 := (a8).add ((((h.v6).mul (b.c12) h.scale (by decide) (by decide)).mul (b.r11) h.scale (by decide) (by decide)).times k4)
  have a10 := (a9).add ((((h.v7).mul (b.c12) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k4)
  have a11 := (a10).sub ((((h.l9).mul (b.c12) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k4)
  have a12 := (a11).sub (((((h.v2).mul (h.v4) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).mul (b.r11) h.scale (by decide) (by decide)).times k0)
  have a13 := (a12).sub (((((h.v2).cross (h.v5) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k5)
  have a14 := (a13).sub (((((h.v3).mul (h.v4) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k0)
  have a15 := (a14).sub (((((h.v4).mul (h.w2) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).mul (b.r11) h.scale (by decide) (by decide)).times k1)
  have a16 := (a15).sub (((((h.v4).mul (h.w3) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k1)
  have a17 := (a16).sub (((((h.v5).cross (h.w2) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k1)
  apply (a17).adjust
  · ring
  · ring
  ring

#print axioms piece10x1

theorem piece10x2 [CharZero K] (a : Final.Tail T V P Q) (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 29 (- 2*L 2*r*t+3/4*L 4*V 6*r*t+1/2*L 4*W 2*r*t- 3/4*P 6*V 6*V 5*s- 1/4*P 6*V 6*W 1*s- 1/4*P 6*V 5*W 2*s
      +P 6*V 3*s+3/8*P 4*V 5*s+1/4*P 4*W 2*r+1/4*P 4*W 1*s+3/8*P 3*V 6*s- P 2*r- 3/4*V 6*V 2*r*s
      +9/8*V 6*r*t^2- 1/2*V 2*W 2*r*s+2*V 0*r*s- 9/4*W 2*r*t^2- 4*r*s*t)
      (- 3/32*x.y 30*(μ*x.d)^4*(μ^2*r)*x.z+1/8*x.y 29*(μ*x.d)^4*(μ^2*s)- 233/4*x.a*(μ*x.d)^4*(μ^2*r)
      +102*x.a*(μ*x.d)^2*(μ^2*r)*(μ^2*t)- 9*x.a*(μ^2*r)*(μ^2*t)^2+14/3*(μ*x.d)^3*(μ*x.f)*(μ^2*r)
      +6*(μ*x.d)^2*(μ^2*r)*(μ^2*s)- 6*(μ*x.d)*(μ*x.f)*(μ^2*r)*(μ^2*t)- 4*(μ^2*r)*(μ^2*s)*(μ^2*t))
      (- 385/3072*x.y 30^3*(μ*x.d)^3*(μ^2*r)*x.z^3+35/64*x.y 30^3*(μ*x.d)*(μ^2*r)*(μ^2*t)*x.z^3
      +245/768*x.y 30^2*x.y 29*(μ*x.d)^3*(μ^2*s)*x.z^2- 3219/128*x.y 30^2*x.a*(μ*x.d)^3*(μ^2*r)*x.z^2
      +711/32*x.y 30^2*x.a*(μ*x.d)*(μ^2*r)*(μ^2*t)*x.z^2- 3/8*x.y 30^2*x.b*(μ*x.d)^3*(μ^2*s)*x.z^2
      +99/64*x.y 30^2*(μ*x.d)^2*(μ*x.f)*(μ^2*r)*x.z^2+3/128*x.y 30^2*(μ*x.d)^2*(μ*x.g)*(μ^2*s)*x.z^2
      +21/16*x.y 30^2*(μ*x.d)*(μ^2*r)*(μ^2*s)*x.z^2- 9/16*x.y 30^2*(μ*x.f)*(μ^2*r)*(μ^2*t)*x.z^2
      +227/24*x.y 30*x.y 29*x.a*(μ*x.d)^3*(μ^2*s)*x.z
      - 215/384*x.y 30*x.y 29*(μ*x.d)^2*(μ*x.f)*(μ^2*s)*x.z+37/96*x.y 30*x.y 28*(μ*x.d)^3*(μ^2*r)*x.z
      - 7/4*x.y 30*x.y 28*(μ*x.d)*(μ^2*r)*(μ^2*t)*x.z- 29/96*x.y 30*x.y 27*(μ*x.d)^3*(μ^2*s)*x.z^2
      +1303/16*x.y 30*x.a^2*(μ*x.d)^3*(μ^2*r)*x.z- 141/2*x.y 30*x.a^2*(μ*x.d)*(μ^2*r)*(μ^2*t)*x.z
      +91/2*x.y 30*x.a*x.b*(μ*x.d)^3*(μ^2*s)*x.z- 7*x.y 30*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*r)*x.z
      - 27/8*x.y 30*x.a*(μ*x.d)^2*(μ*x.g)*(μ^2*s)*x.z- 13/2*x.y 30*x.a*(μ*x.d)*(μ^2*r)*(μ^2*s)*x.z
      +3*x.y 30*x.a*(μ*x.f)*(μ^2*r)*(μ^2*t)*x.z- 51/16*x.y 30*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*s)*x.z
      +9/32*x.y 30*(μ*x.d)^2*(μ*x.e)*(μ^2*s)*x.z+11/96*x.y 30*(μ*x.d)*(μ*x.f)^2*(μ^2*r)*x.z
      +3/16*x.y 30*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*s)*x.z+1/3*x.y 30*(μ*x.f)*(μ^2*r)*(μ^2*s)*x.z
      - 1/8*x.y 29*x.y 28*(μ*x.d)^3*(μ^2*s)+109/4*x.y 29*x.a^2*(μ*x.d)^3*(μ^2*s)
      - 59/16*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*s)+1/8*x.y 29*(μ*x.d)*(μ*x.f)^2*(μ^2*s)
      +325/4*x.y 28*x.a*(μ*x.d)^3*(μ^2*r)- 72*x.y 28*x.a*(μ*x.d)*(μ^2*r)*(μ^2*t)
      - 5*x.y 28*(μ*x.d)^2*(μ*x.f)*(μ^2*r)- 4*x.y 28*(μ*x.d)*(μ^2*r)*(μ^2*s)
      +2*x.y 28*(μ*x.f)*(μ^2*r)*(μ^2*t)- 131/12*x.y 27*x.a*(μ*x.d)^3*(μ^2*s)*x.z
      +2/3*x.y 27*(μ*x.d)^2*(μ*x.f)*(μ^2*s)*x.z- 1/3*x.y 26*(μ*x.d)^3*(μ^2*r)*x.z
      +2*x.y 26*(μ*x.d)*(μ^2*r)*(μ^2*t)*x.z+4277/6*x.a^3*(μ*x.d)^3*(μ^2*r)
      - 146*x.a^3*(μ*x.d)*(μ^2*r)*(μ^2*t)- 740*x.a^2*x.b*(μ*x.d)^3*(μ^2*s)
      - 99*x.a^2*(μ*x.d)^2*(μ*x.f)*(μ^2*r)+51/2*x.a^2*(μ*x.d)^2*(μ*x.g)*(μ^2*s)
      - 48*x.a^2*(μ*x.d)*(μ^2*r)*(μ^2*s)+12*x.a^2*(μ*x.f)*(μ^2*r)*(μ^2*t)
      +91/2*x.a*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*s)- 9/4*x.a*(μ*x.d)^2*(μ*x.e)*(μ^2*s)
      +11/4*x.a*(μ*x.d)*(μ*x.f)^2*(μ^2*r)- 3/2*x.a*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*s)
      +4*x.a*(μ*x.f)*(μ^2*r)*(μ^2*s)+1/27*(μ*x.f)^3*(μ^2*r)) := by
  have k0 : v (3/4:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 4 (by decide) (by decide)
  have k1 : v (1/2:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 2 (by decide) (by decide)
  have k2 : v (3/8:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 8 (by decide) (by decide)
  have k3 : v (1/4:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 4 (by decide) (by decide)
  have k4 : v (9/8:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 9 8 (by decide) (by decide)
  have k5 : v 2=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 2 (by decide)
  have k6 : v (9/4:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 9 4 (by decide) (by decide)
  have k7 : v 4=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 4 (by decide)
  have a1 := (((((h.l8).mul (h.v2) h.scale (by decide) (by decide)).mul (b.r11) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0).add (((((h.l8).mul (h.w2) h.scale (by decide) (by decide)).mul (b.r11) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a2 := (a1).add (((h.p14).cross (h.v5) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide))
  have a3 := (a2).add ((((h.p16).mul (h.v3) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k2)
  have a4 := (a3).add ((((h.p16).mul (h.w2) h.scale (by decide) (by decide)).mul (b.r11) h.scale (by decide) (by decide)).times k3)
  have a5 := (a4).add ((((h.p16).mul (h.w3) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k3)
  have a6 := (a5).add ((((h.p17).cross (h.v2) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k2)
  have a7 := (a6).add (((((h.v2).mul (b.r11) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k4)
  have a8 := (a7).add ((((h.v8).mul (b.r11) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k5)
  have a9 := (a8).sub ((((h.l10).mul (b.r11) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k5)
  have a10 := (a9).sub (((((h.p14).cross (h.v2) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k0)
  have a11 := (a10).sub (((((h.p14).cross (h.v2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k3)
  have a12 := (a11).sub (((((h.p14).mul (h.v3) h.scale (by decide) (by decide)).cross (h.w2) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k3)
  have a13 := (a12).sub ((tailp18 a l h).mul (b.r11) h.scale (by decide) (by decide))
  have a14 := (a13).sub (((((h.v2).cross (h.v6) h.scale (by decide) (by decide)).mul (b.r11) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k0)
  have a15 := (a14).sub (((((h.v6).cross (h.w2) h.scale (by decide) (by decide)).mul (b.r11) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k1)
  have a16 := (a15).sub (((((h.w2).mul (b.r11) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k6)
  have a17 := (a16).sub ((((b.r11).mul (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k7)
  apply (a17).adjust
  · ring
  · ring
  ring

#print axioms piece10x2

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}

theorem piece10x3 [CharZero K] (a : Final.Tail T V P Q) (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 29 (3/8*L 6*V 5*s^2+1/4*L 6*W 1*s^2+3/8*L 5*V 6*s^2+1/4*L 5*W 2*s^2- L 3*s^2+1/4*P 3*W 2*s- P 1*s
      +P 11*T 2*s+P 11*s^2- 3/4*V 6^2*V 5*W 2*s^2- 1/4*V 6^2*W 2*W 1*s^2- 1/4*V 6*V 5*W 2^2*s^2
      +3/8*V 6*V 4*W 1*s^2+11/8*V 6*V 3*W 2*s^2+3/8*V 5*V 4*W 2*s^2+1/2*V 4*W 2*W 1*s^2
      +1/4*V 3*W 2^2*s^2- V 2*W 1*s^2)
      (- 1/8*x.y 29*(μ*x.d)^4*(μ^2*s)- 59*x.b*(μ*x.d)^4*(μ^2*s)+14/3*(μ*x.d)^3*(μ*x.g)*(μ^2*s))
      (- 75/256*x.y 30^2*x.y 29*(μ*x.d)^3*(μ^2*s)*x.z^2- 819/32*x.y 30^2*x.b*(μ*x.d)^3*(μ^2*s)*x.z^2
      +201/128*x.y 30^2*(μ*x.d)^2*(μ*x.g)*(μ^2*s)*x.z^2- 73/24*x.y 30*x.y 29*x.a*(μ*x.d)^3*(μ^2*s)*x.z
      +103/384*x.y 30*x.y 29*(μ*x.d)^2*(μ*x.f)*(μ^2*s)*x.z- 29/32*x.y 30*x.y 29*(μ*x.d)*(μ^2*s)^2*x.z
      +25/96*x.y 30*x.y 27*(μ*x.d)^3*(μ^2*s)*x.z^2+84*x.y 30*x.a*x.b*(μ*x.d)^3*(μ^2*s)*x.z
      - 39/8*x.y 30*x.a*(μ*x.d)^2*(μ*x.g)*(μ^2*s)*x.z- 45/16*x.y 30*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*s)*x.z
      +3/32*x.y 30*(μ*x.d)^2*(μ*x.e)*(μ^2*s)*x.z+7/48*x.y 30*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*s)*x.z
      +5/12*x.y 29*x.y 28*(μ*x.d)^3*(μ^2*s)+31/4*x.y 29*x.a^2*(μ*x.d)^3*(μ^2*s)
      - 9/16*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*s)- 2*x.y 29*x.a*(μ*x.d)*(μ^2*s)^2
      +1/12*x.y 29*(μ*x.f)*(μ^2*s)^2+82*x.y 28*x.b*(μ*x.d)^3*(μ^2*s)
      - 5*x.y 28*(μ*x.d)^2*(μ*x.g)*(μ^2*s)+43/12*x.y 27*x.a*(μ*x.d)^3*(μ^2*s)*x.z
      - 1/3*x.y 27*(μ*x.d)^2*(μ*x.f)*(μ^2*s)*x.z+x.y 27*(μ*x.d)*(μ^2*s)^2*x.z
      - 1/3*x.y 25*(μ*x.d)^3*(μ^2*s)+1334*x.a^2*x.b*(μ*x.d)^3*(μ^2*s)
      - 123/2*x.a^2*(μ*x.d)^2*(μ*x.g)*(μ^2*s)- 215/2*x.a*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*s)
      +90*x.a*x.b*(μ*x.d)*(μ^2*s)^2- 39/4*x.a*(μ*x.d)^2*(μ*x.e)*(μ^2*s)
      +7/2*x.a*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*s)- 3*x.a*(μ*x.g)*(μ^2*s)^2- x.b*(μ*x.f)*(μ^2*s)^2
      +(μ*x.d)*(μ*x.e)*(μ*x.f)*(μ^2*s)+3/2*(μ*x.e)*(μ^2*s)^2+1/9*(μ*x.f)^2*(μ*x.g)*(μ^2*s)) := by
  have k0 : v (3/8:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 8 (by decide) (by decide)
  have k1 : v (1/4:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 4 (by decide) (by decide)
  have k2 : v (11/8:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 11 8 (by decide) (by decide)
  have k3 : v (1/2:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 2 (by decide) (by decide)
  have k4 : v (3/4:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 4 (by decide) (by decide)
  have a1 := (((((h.l6).mul (h.v3) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k0).add (((((h.l6).mul (h.w3) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k1)
  have a2 := (a1).add (((((h.l7).mul (h.v2) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k0)
  have a3 := (a2).add (((((h.l7).mul (h.w2) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k1)
  have a4 := (a3).add ((((h.p17).cross (h.w2) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k1)
  have a5 := (a4).add (((h.p9).cross (h.t10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide))
  have a6 := (a5).add (((h.p9).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide))
  have a7 := (a6).add ((((((h.v2).mul (h.v4) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k0)
  have a8 := (a7).add ((((((h.v2).cross (h.v5) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k2)
  have a9 := (a8).add ((((((h.v3).mul (h.v4) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k0)
  have a10 := (a9).add ((((((h.v4).mul (h.w2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k3)
  have a11 := (a10).add ((((((h.v5).cross (h.w2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k1)
  have a12 := (a11).sub (((h.l9).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide))
  have a13 := (a12).sub ((tailp19 a l h).mul (b.s10) h.scale (by decide) (by decide))
  have a14 := (a13).sub (((((((h.v2).cross (h.v2) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k4)
  have a15 := (a14).sub (((((((h.v2).cross (h.v2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k1)
  have a16 := (a15).sub (((((((h.v2).mul (h.v3) h.scale (by decide) (by decide)).cross (h.w2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k1)
  have a17 := (a16).sub ((((h.v6).mul (h.w3) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide))
  apply (a17).adjust
  · ring
  · ring
  ring

#print axioms piece10x3

theorem piece10x4 [CharZero K] (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 29 (- 2*L 1*s*t- 3/2*L 6*V 6*V 5*s*t- 1/2*L 6*V 6*W 1*s*t- 1/2*L 6*V 5*W 2*s*t+2*L 6*V 3*s*t
      +3/4*L 4*V 5*s*t+1/2*L 4*W 1*s*t+3/4*L 3*V 6*s*t+1/2*L 3*W 2*s*t+3/4*P 8*T 8*V 6*V 5*t
      +1/4*P 8*T 8*V 6*W 1*t+1/4*P 8*T 8*V 5*W 2*t- P 8*T 8*V 3*t- 3/4*P 11*V 6*s*t+1/2*P 11*W 2*s*t
      +9/8*V 5*s*t^2- V 1*W 2*s^2- 9/4*W 1*s*t^2)
      (- 31/24*x.y 30*x.y 29*(μ*x.d)^4*(μ^2*t)*x.z+4/3*x.y 27*(μ*x.d)^4*(μ^2*t)*x.z
      +40*x.a*x.b*(μ*x.d)^4*(μ^2*t)+102*x.b*(μ*x.d)^2*(μ^2*s)*(μ^2*t)- 9*x.b*(μ^2*s)*(μ^2*t)^2
      - 6*(μ*x.d)*(μ*x.g)*(μ^2*s)*(μ^2*t))
      (- 279/1024*x.y 30^3*x.y 29*(μ*x.d)^3*(μ^2*t)*x.z^3+93/64*x.y 30^2*x.y 29*x.a*(μ*x.d)^3*(μ^2*t)*x.z^2
      - 31/384*x.y 30^2*x.y 29*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z^2
      +105/64*x.y 30^2*x.y 29*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z^2
      +9/32*x.y 30^2*x.y 27*(μ*x.d)^3*(μ^2*t)*x.z^3+135/16*x.y 30^2*x.a*x.b*(μ*x.d)^3*(μ^2*t)*x.z^2
      +711/32*x.y 30^2*x.b*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z^2- 9/16*x.y 30^2*(μ*x.g)*(μ^2*s)*(μ^2*t)*x.z^2
      +31/32*x.y 30*x.y 29*x.y 28*(μ*x.d)^3*(μ^2*t)*x.z
      +93/16*x.y 30*x.y 29*x.a^2*(μ*x.d)^3*(μ^2*t)*x.z
      - 31/16*x.y 30*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z
      +7/2*x.y 30*x.y 29*x.a*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z
      +31/288*x.y 30*x.y 29*(μ*x.d)*(μ*x.f)^2*(μ^2*t)*x.z+1/32*x.y 30*x.y 29*(μ*x.d)*(μ^2*s)^2*x.z
      - 7/12*x.y 30*x.y 29*(μ*x.f)*(μ^2*s)*(μ^2*t)*x.z- 3/2*x.y 30*x.y 27*x.a*(μ*x.d)^3*(μ^2*t)*x.z^2
      +1/12*x.y 30*x.y 27*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z^2
      - 7/4*x.y 30*x.y 27*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z^2- 45*x.y 30*x.a^2*x.b*(μ*x.d)^3*(μ^2*t)*x.z
      +5/2*x.y 30*x.a*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z
      - 171/2*x.y 30*x.a*x.b*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z+9/4*x.y 30*x.a*(μ*x.g)*(μ^2*s)*(μ^2*t)*x.z
      - 5/4*x.y 30*x.b*(μ*x.d)*(μ^2*s)^2*x.z+3/2*x.y 30*x.b*(μ*x.f)*(μ^2*s)*(μ^2*t)*x.z
      - 1/4*x.y 30*(μ*x.e)*(μ^2*s)*(μ^2*t)*x.z+1/12*x.y 30*(μ*x.g)*(μ^2*s)^2*x.z
      - 7/4*x.y 29*x.y 28*(μ*x.d)*(μ^2*s)*(μ^2*t)- 15*x.y 29*x.a^2*(μ*x.d)*(μ^2*s)*(μ^2*t)
      +3/4*x.y 29*x.a*(μ*x.d)*(μ^2*s)^2+3/4*x.y 29*x.a*(μ*x.f)*(μ^2*s)*(μ^2*t)
      - x.y 28*x.y 27*(μ*x.d)^3*(μ^2*t)*x.z- 30*x.y 28*x.a*x.b*(μ*x.d)^3*(μ^2*t)
      - 72*x.y 28*x.b*(μ*x.d)*(μ^2*s)*(μ^2*t)+2*x.y 28*(μ*x.g)*(μ^2*s)*(μ^2*t)
      - 6*x.y 27*x.a^2*(μ*x.d)^3*(μ^2*t)*x.z+2*x.y 27*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z
      - 4*x.y 27*x.a*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z- 1/9*x.y 27*(μ*x.d)*(μ*x.f)^2*(μ^2*t)*x.z
      +2/3*x.y 27*(μ*x.f)*(μ^2*s)*(μ^2*t)*x.z+2*x.y 25*(μ*x.d)*(μ^2*s)*(μ^2*t)
      - 180*x.a^3*x.b*(μ*x.d)^3*(μ^2*t)+60*x.a^2*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)
      - 306*x.a^2*x.b*(μ*x.d)*(μ^2*s)*(μ^2*t)- 6*x.a^2*(μ*x.g)*(μ^2*s)*(μ^2*t)
      - 10/3*x.a*x.b*(μ*x.d)*(μ*x.f)^2*(μ^2*t)- 30*x.a*x.b*(μ*x.d)*(μ^2*s)^2
      +38*x.a*x.b*(μ*x.f)*(μ^2*s)*(μ^2*t)+3*x.a*(μ*x.e)*(μ^2*s)*(μ^2*t)+2*x.a*(μ*x.g)*(μ^2*s)^2) := by
  have k0 : v 2=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 2 (by decide)
  have k1 : v (3/4:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 4 (by decide) (by decide)
  have k2 : v (1/2:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 2 (by decide) (by decide)
  have k3 : v (1/4:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 4 (by decide) (by decide)
  have k4 : v (9/8:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 9 8 (by decide) (by decide)
  have k5 : v (3/2:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 2 (by decide) (by decide)
  have k6 : v (9/4:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 9 4 (by decide) (by decide)
  have a1 := (((((h.l6).cross (h.v5) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0).add (((((h.l8).mul (h.v3) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a2 := (a1).add (((((h.l8).mul (h.w3) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k2)
  have a3 := (a2).add (((((h.l9).cross (h.v2) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a4 := (a3).add (((((h.l9).cross (h.w2) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k2)
  have a5 := (a4).add ((((((h.p12).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a6 := (a5).add ((((((h.p12).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k3)
  have a7 := (a6).add ((((((h.p12).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k3)
  have a8 := (a7).add (((((h.p9).cross (h.w2) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k2)
  have a9 := (a8).add (((((h.v3).mul (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k4)
  have a10 := (a9).sub ((((h.l11).mul (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a11 := (a10).sub ((((((h.l6).cross (h.v2) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k5)
  have a12 := (a11).sub ((((((h.l6).cross (h.v2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k2)
  have a13 := (a12).sub ((((((h.l6).mul (h.v3) h.scale (by decide) (by decide)).cross (h.w2) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k2)
  have a14 := (a13).sub ((((h.p12).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v5) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a15 := (a14).sub (((((h.p9).cross (h.v2) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a16 := (a15).sub ((((h.v7).mul (h.w2) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide))
  have a17 := (a16).sub (((((h.w3).mul (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k6)
  apply (a17).adjust
  · ring
  · ring
  ring

#print axioms piece10x4

theorem piece10x5 [CharZero K] (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 29 (- 3/8*P 8*T 6*V 5*t- 1/4*P 8*T 6*W 1*t- 3/8*P 8*T 5*V 6*t- 1/4*P 8*T 5*W 2*t+P 8*T 3*t
      - 3/4*P 8*V 6*V 5*W 0*t- 1/4*P 8*V 6*W 1*W 0*t- 1/4*P 8*V 5*W 2*W 0*t+P 8*V 3*W 0*t
      - 3/4*P 6*V 6*V 5*W 2*t- 1/4*P 6*V 6*W 2*W 1*t- 1/4*P 6*V 5*W 2^2*t+3/8*P 6*V 5*W 0*t
      +P 6*V 3*W 2*t+1/4*P 6*W 1*W 0*t+3/8*P 5*V 6*W 0*t+1/4*P 5*W 2*W 0*t- 3/4*P 4*V 6*V 5*t)
      (205/64*x.y 30*x.y 29*(μ*x.d)^4*(μ^2*t)*x.z- 93/8*x.y 30*x.b*(μ*x.d)^4*(μ^2*t)*x.z
      +3/4*x.y 30*(μ*x.d)^3*(μ*x.g)*(μ^2*t)*x.z- 93/8*x.y 29*x.a*(μ*x.d)^4*(μ^2*t)
      +3/4*x.y 29*(μ*x.d)^3*(μ*x.f)*(μ^2*t)- 4*x.y 27*(μ*x.d)^4*(μ^2*t)*x.z
      - 3*x.a*x.b*(μ*x.d)^4*(μ^2*t)- 4*x.a*(μ*x.d)^3*(μ*x.g)*(μ^2*t)- 4*x.b*(μ*x.d)^3*(μ*x.f)*(μ^2*t)
      +2*(μ*x.d)^3*(μ*x.e)*(μ^2*t))
      (3713/2048*x.y 30^3*x.y 29*(μ*x.d)^3*(μ^2*t)*x.z^3- 1463/256*x.y 30^3*x.b*(μ*x.d)^3*(μ^2*t)*x.z^3
      +41/128*x.y 30^3*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z^3
      - 7603/768*x.y 30^2*x.y 29*x.a*(μ*x.d)^3*(μ^2*t)*x.z^2
      +245/384*x.y 30^2*x.y 29*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z^2
      - 145/64*x.y 30^2*x.y 27*(μ*x.d)^3*(μ^2*t)*x.z^3+75/32*x.y 30^2*x.a*x.b*(μ*x.d)^3*(μ^2*t)*x.z^2
      - 39/32*x.y 30^2*x.a*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z^2
      - 15/32*x.y 30^2*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z^2
      +21/64*x.y 30^2*(μ*x.d)^2*(μ*x.e)*(μ^2*t)*x.z^2
      - 1009/192*x.y 30*x.y 29*x.y 28*(μ*x.d)^3*(μ^2*t)*x.z
      +839/32*x.y 30*x.y 29*x.a^2*(μ*x.d)^3*(μ^2*t)*x.z
      +17/4*x.y 30*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z
      - 73/192*x.y 30*x.y 29*(μ*x.d)*(μ*x.f)^2*(μ^2*t)*x.z
      +73/4*x.y 30*x.y 28*x.b*(μ*x.d)^3*(μ^2*t)*x.z- x.y 30*x.y 28*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z
      +139/24*x.y 30*x.y 27*x.a*(μ*x.d)^3*(μ^2*t)*x.z^2
      - 5/12*x.y 30*x.y 27*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z^2+9/8*x.y 30*x.y 25*(μ*x.d)^3*(μ^2*t)*x.z
      +1127/4*x.y 30*x.a^2*x.b*(μ*x.d)^3*(μ^2*t)*x.z+3*x.y 30*x.a^2*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z
      - 61/2*x.y 30*x.a*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z+3/2*x.y 30*x.a*(μ*x.d)^2*(μ*x.e)*(μ^2*t)*x.z
      - 1/4*x.y 30*x.a*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*t)*x.z
      +1/2*x.y 30*x.b*(μ*x.d)*(μ*x.f)^2*(μ^2*t)*x.z- 1/8*x.y 30*(μ*x.d)*(μ*x.e)*(μ*x.f)*(μ^2*t)*x.z
      +73/4*x.y 29*x.y 28*x.a*(μ*x.d)^3*(μ^2*t)- x.y 29*x.y 28*(μ*x.d)^2*(μ*x.f)*(μ^2*t)
      +9/8*x.y 29*x.y 26*(μ*x.d)^3*(μ^2*t)*x.z+329/4*x.y 29*x.a^3*(μ*x.d)^3*(μ^2*t)
      - 15/2*x.y 29*x.a^2*(μ*x.d)^2*(μ*x.f)*(μ^2*t)+17/3*x.y 28*x.y 27*(μ*x.d)^3*(μ^2*t)*x.z
      - x.y 28*x.a*x.b*(μ*x.d)^3*(μ^2*t)+3*x.y 28*x.a*(μ*x.d)^2*(μ*x.g)*(μ^2*t)
      +3*x.y 28*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)- 3/2*x.y 28*(μ*x.d)^2*(μ*x.e)*(μ^2*t)
      - 20*x.y 27*x.a^2*(μ*x.d)^3*(μ^2*t)*x.z- 4*x.y 27*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z
      +1/3*x.y 27*(μ*x.d)*(μ*x.f)^2*(μ^2*t)*x.z- 2*x.y 23*(μ*x.d)^3*(μ^2*t)*x.z
      - 1782*x.a^3*x.b*(μ*x.d)^3*(μ^2*t)+18*x.a^3*(μ*x.d)^2*(μ*x.g)*(μ^2*t)
      +162*x.a^2*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)- 9*x.a^2*(μ*x.d)^2*(μ*x.e)*(μ^2*t)
      - 6*x.a^2*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*t)- 9*x.a*x.b*(μ*x.d)*(μ*x.f)^2*(μ^2*t)
      +3*x.a*(μ*x.d)*(μ*x.e)*(μ*x.f)*(μ^2*t)+1/3*x.a*(μ*x.f)^2*(μ*x.g)*(μ^2*t)
      +1/3*x.b*(μ*x.f)^3*(μ^2*t)- 1/6*(μ*x.e)*(μ*x.f)^2*(μ^2*t)) := by
  have k0 : v (3/8:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 8 (by decide) (by decide)
  have k1 : v (1/4:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 4 (by decide) (by decide)
  have k2 : v (3/4:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 4 (by decide) (by decide)
  have a1 := (((h.p12).mul (h.t9) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).add ((((h.p12).mul (h.v5) h.scale (by decide) (by decide)).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a2 := (a1).add (((((h.p14).mul (h.v3) h.scale (by decide) (by decide)).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a3 := (a2).add ((((h.p14).cross (h.v5) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a4 := (a3).add (((((h.p14).mul (h.w3) h.scale (by decide) (by decide)).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a5 := (a4).add (((((h.p15).mul (h.v2) h.scale (by decide) (by decide)).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a6 := (a5).add (((((h.p15).mul (h.w2) h.scale (by decide) (by decide)).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a7 := (a6).sub (((((h.p12).mul (h.t6) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a8 := (a7).sub (((((h.p12).mul (h.t6) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a9 := (a8).sub (((((h.p12).mul (h.t7) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a10 := (a9).sub (((((h.p12).mul (h.t7) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a11 := (a10).sub ((((((h.p12).mul (h.v2) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k2)
  have a12 := (a11).sub ((((((h.p12).mul (h.v2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a13 := (a12).sub ((((((h.p12).mul (h.v3) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a14 := (a13).sub ((((((h.p14).cross (h.v2) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k2)
  have a15 := (a14).sub ((((((h.p14).cross (h.v2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a16 := (a15).sub ((((((h.p14).mul (h.v3) h.scale (by decide) (by decide)).cross (h.w2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a17 := (a16).sub (((((h.p16).mul (h.v2) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k2)
  apply (a17).adjust
  · ring
  · ring
  ring

#print axioms piece10x5

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
