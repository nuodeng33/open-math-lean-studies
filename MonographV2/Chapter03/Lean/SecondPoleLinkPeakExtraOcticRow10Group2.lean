import SecondPoleLinkPeakExtraOcticRow10Group1

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}

theorem piece10x6 [CharZero K] (a : Final.Tail T V P Q) (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 29 (3/8*L 2*V 5*t^2- 3/4*L 2*W 1*t^2+3/8*L 1*V 6*t^2- 3/4*L 1*W 2*t^2- 3/4*L 6*V 6*V 5*W 2*t^2
      +1/8*P 4*V 6*W 1*t+1/8*P 4*V 5*W 2*t+P 4*V 3*t+1/2*P 4*W 2*W 1*t+3/8*P 3*V 6*W 2*t
      +1/4*P 3*W 2^2*t- P 3*W 0*t+3/8*P 2*V 5*t- 3/4*P 2*W 1*t+3/8*P 1*V 6*t- 3/4*P 1*W 2*t
      - 3/8*P 11*T 2*V 6*t- 1/4*P 11*T 2*W 2*t)
      (193/192*x.y 30*x.y 29*(μ*x.d)^4*(μ^2*t)*x.z+93/8*x.y 30*x.b*(μ*x.d)^4*(μ^2*t)*x.z
      - 9/8*x.y 30*x.b*(μ*x.d)^2*(μ^2*t)^2*x.z- 3/4*x.y 30*(μ*x.d)^3*(μ*x.g)*(μ^2*t)*x.z
      +93/8*x.y 29*x.a*(μ*x.d)^4*(μ^2*t)- 9/8*x.y 29*x.a*(μ*x.d)^2*(μ^2*t)^2
      - 3/4*x.y 29*(μ*x.d)^3*(μ*x.f)*(μ^2*t)- 2/3*x.y 27*(μ*x.d)^4*(μ^2*t)*x.z
      - 2021*x.a*x.b*(μ*x.d)^4*(μ^2*t)+306*x.a*x.b*(μ*x.d)^2*(μ^2*t)^2
      +116*x.a*(μ*x.d)^3*(μ*x.g)*(μ^2*t)- 9*x.a*(μ*x.d)*(μ*x.g)*(μ^2*t)^2
      +116*x.b*(μ*x.d)^3*(μ*x.f)*(μ^2*t)- 9*x.b*(μ*x.d)*(μ*x.f)*(μ^2*t)^2- 9*(μ*x.d)^3*(μ*x.e)*(μ^2*t)
      - 6*(μ*x.d)^2*(μ*x.f)*(μ*x.g)*(μ^2*t))
      (- 5451/2048*x.y 30^3*x.y 29*(μ*x.d)^3*(μ^2*t)*x.z^3- 517/256*x.y 30^3*x.b*(μ*x.d)^3*(μ^2*t)*x.z^3
      +231/512*x.y 30^3*x.b*(μ*x.d)*(μ^2*t)^2*x.z^3+59/256*x.y 30^3*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z^3
      - 11429/768*x.y 30^2*x.y 29*x.a*(μ*x.d)^3*(μ^2*t)*x.z^2
      +903/512*x.y 30^2*x.y 29*x.a*(μ*x.d)*(μ^2*t)^2*x.z^2
      +773/768*x.y 30^2*x.y 29*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z^2
      - 3/512*x.y 30^2*x.y 29*(μ*x.f)*(μ^2*t)^2*x.z^2+201/64*x.y 30^2*x.y 27*(μ*x.d)^3*(μ^2*t)*x.z^3
      - 28089/32*x.y 30^2*x.a*x.b*(μ*x.d)^3*(μ^2*t)*x.z^2
      +1071/16*x.y 30^2*x.a*x.b*(μ*x.d)*(μ^2*t)^2*x.z^2
      +591/16*x.y 30^2*x.a*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z^2- 57/64*x.y 30^2*x.a*(μ*x.g)*(μ^2*t)^2*x.z^2
      +579/16*x.y 30^2*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z^2- 51/64*x.y 30^2*x.b*(μ*x.f)*(μ^2*t)^2*x.z^2
      - 87/32*x.y 30^2*(μ*x.d)^2*(μ*x.e)*(μ^2*t)*x.z^2
      - 9/8*x.y 30^2*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*t)*x.z^2
      +349/64*x.y 30*x.y 29*x.y 28*(μ*x.d)^3*(μ^2*t)*x.z
      - 11867/96*x.y 30*x.y 29*x.a^2*(μ*x.d)^3*(μ^2*t)*x.z
      +177/32*x.y 30*x.y 29*x.a^2*(μ*x.d)*(μ^2*t)^2*x.z
      +575/48*x.y 30*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z
      - 3/64*x.y 30*x.y 29*x.a*(μ*x.f)*(μ^2*t)^2*x.z
      - 41/192*x.y 30*x.y 29*(μ*x.d)*(μ*x.f)^2*(μ^2*t)*x.z
      +25/4*x.y 30*x.y 28*x.b*(μ*x.d)^3*(μ^2*t)*x.z- 3/2*x.y 30*x.y 28*x.b*(μ*x.d)*(μ^2*t)^2*x.z
      - 3/4*x.y 30*x.y 28*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z
      +497/24*x.y 30*x.y 27*x.a*(μ*x.d)^3*(μ^2*t)*x.z^2- 9/4*x.y 30*x.y 27*x.a*(μ*x.d)*(μ^2*t)^2*x.z^2
      - 4/3*x.y 30*x.y 27*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z^2- 33/8*x.y 30*x.y 25*(μ*x.d)^3*(μ^2*t)*x.z
      +10201/4*x.y 30*x.a^2*x.b*(μ*x.d)^3*(μ^2*t)*x.z- 1485/8*x.y 30*x.a^2*x.b*(μ*x.d)*(μ^2*t)^2*x.z
      - 477/4*x.y 30*x.a^2*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z+9/4*x.y 30*x.a^2*(μ*x.g)*(μ^2*t)^2*x.z
      - 139*x.y 30*x.a*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z+51/8*x.y 30*x.a*x.b*(μ*x.f)*(μ^2*t)^2*x.z
      +87/8*x.y 30*x.a*(μ*x.d)^2*(μ*x.e)*(μ^2*t)*x.z
      +11/2*x.y 30*x.a*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*t)*x.z+x.y 30*x.b*(μ*x.d)*(μ*x.f)^2*(μ^2*t)*x.z
      - 3/8*x.y 30*(μ*x.d)*(μ*x.e)*(μ*x.f)*(μ^2*t)*x.z+25/4*x.y 29*x.y 28*x.a*(μ*x.d)^3*(μ^2*t)
      - 3/2*x.y 29*x.y 28*x.a*(μ*x.d)*(μ^2*t)^2- 3/4*x.y 29*x.y 28*(μ*x.d)^2*(μ*x.f)*(μ^2*t)
      - 33/8*x.y 29*x.y 26*(μ*x.d)^3*(μ^2*t)*x.z+651/4*x.y 29*x.a^3*(μ*x.d)^3*(μ^2*t)
      - 153/8*x.y 29*x.a^3*(μ*x.d)*(μ^2*t)^2- 81/4*x.y 29*x.a^2*(μ*x.d)^2*(μ*x.f)*(μ^2*t)
      +9/4*x.y 29*x.a^2*(μ*x.f)*(μ^2*t)^2+3/4*x.y 29*x.a*(μ*x.d)*(μ*x.f)^2*(μ^2*t)
      - 3*x.y 28*x.y 27*(μ*x.d)^3*(μ^2*t)*x.z+2839*x.y 28*x.a*x.b*(μ*x.d)^3*(μ^2*t)
      - 216*x.y 28*x.a*x.b*(μ*x.d)*(μ^2*t)^2- 121*x.y 28*x.a*(μ*x.d)^2*(μ*x.g)*(μ^2*t)
      +3*x.y 28*x.a*(μ*x.g)*(μ^2*t)^2- 121*x.y 28*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)
      +3*x.y 28*x.b*(μ*x.f)*(μ^2*t)^2+9*x.y 28*(μ*x.d)^2*(μ*x.e)*(μ^2*t)
      +4*x.y 28*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*t)+392/3*x.y 27*x.a^2*(μ*x.d)^3*(μ^2*t)*x.z
      - 6*x.y 27*x.a^2*(μ*x.d)*(μ^2*t)^2*x.z- 43/3*x.y 27*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z
      +1/3*x.y 27*(μ*x.d)*(μ*x.f)^2*(μ^2*t)*x.z- 28*x.y 26*x.b*(μ*x.d)^3*(μ^2*t)*x.z
      +3*x.y 26*x.b*(μ*x.d)*(μ^2*t)^2*x.z+2*x.y 26*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z
      - 28*x.y 25*x.a*(μ*x.d)^3*(μ^2*t)+3*x.y 25*x.a*(μ*x.d)*(μ^2*t)^2
      +2*x.y 25*(μ*x.d)^2*(μ*x.f)*(μ^2*t)+6*x.y 23*(μ*x.d)^3*(μ^2*t)*x.z
      +13386*x.a^3*x.b*(μ*x.d)^3*(μ^2*t)- 678*x.a^3*x.b*(μ*x.d)*(μ^2*t)^2
      - 152*x.a^3*(μ*x.d)^2*(μ*x.g)*(μ^2*t)- 9*x.a^3*(μ*x.g)*(μ^2*t)^2
      - 1588*x.a^2*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)+36*x.a^2*x.b*(μ*x.f)*(μ^2*t)^2
      +63*x.a^2*(μ*x.d)^2*(μ*x.e)*(μ^2*t)+12*x.a^2*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*t)
      +37*x.a*x.b*(μ*x.d)*(μ*x.f)^2*(μ^2*t)- 6*x.a*(μ*x.d)*(μ*x.e)*(μ*x.f)*(μ^2*t)
      +1/3*x.a*(μ*x.f)^2*(μ*x.g)*(μ^2*t)+1/9*x.b*(μ*x.f)^3*(μ^2*t)) := by
  have k0 : v (3/8:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 8 (by decide) (by decide)
  have k1 : v (1/8:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 8 (by decide) (by decide)
  have k2 : v (1/2:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 2 (by decide) (by decide)
  have k3 : v (1/4:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 4 (by decide) (by decide)
  have k4 : v (3/4:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 4 (by decide) (by decide)
  have a1 := (((((h.l10).mul (h.v3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0).add (((((h.l11).mul (h.v2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a2 := (a1).add (((((h.p16).mul (h.v2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a3 := (a2).add (((((h.p16).mul (h.v3) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a4 := (a3).add (((h.p16).mul (h.v5) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a5 := (a4).add (((((h.p16).mul (h.w2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k2)
  have a6 := (a5).add (((((h.p17).cross (h.v2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a7 := (a6).add (((((h.p17).cross (h.w2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k3)
  have a8 := (a7).add ((((tailp18 a l h).mul (h.v3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a9 := (a8).add ((((tailp19 a l h).mul (h.v2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a10 := (a9).sub (((((h.l10).mul (h.w3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k4)
  have a11 := (a10).sub (((((h.l11).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k4)
  have a12 := (a11).sub (((((((h.l6).cross (h.v2) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k4)
  have a13 := (a12).sub (((h.p17).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a14 := (a13).sub ((((tailp18 a l h).mul (h.w3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k4)
  have a15 := (a14).sub ((((tailp19 a l h).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k4)
  have a16 := (a15).sub (((((h.p9).cross (h.t10) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a17 := (a16).sub (((((h.p9).cross (h.t10) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k3)
  apply (a17).adjust
  · ring
  · ring
  ring

#print axioms piece10x6

theorem piece10x7 [CharZero K] (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 29 (- 1/4*L 6*V 6*W 2*W 1*t^2- 1/4*L 6*V 5*W 2^2*t^2+3/8*L 6*V 5*W 0*t^2+L 6*V 3*W 2*t^2
      +1/4*L 6*W 1*W 0*t^2+3/8*L 5*V 6*W 0*t^2+1/4*L 5*W 2*W 0*t^2- 3/4*L 4*V 6*V 5*t^2
      +1/8*L 4*V 6*W 1*t^2+1/8*L 4*V 5*W 2*t^2+L 4*V 3*t^2+1/2*L 4*W 2*W 1*t^2+3/8*L 3*V 6*W 2*t^2
      +1/4*L 3*W 2^2*t^2- L 3*W 0*t^2- 3/8*P 11*V 6*W 2*t^2- 1/4*P 11*W 2^2*t^2+P 11*W 0*t^2)
      (- 7/2*x.y 30*x.y 29*(μ*x.d)^2*(μ^2*t)^2*x.z+9/8*x.y 30*x.b*(μ*x.d)^2*(μ^2*t)^2*x.z
      +9/8*x.y 29*x.a*(μ*x.d)^2*(μ^2*t)^2+4*x.y 27*(μ*x.d)^2*(μ^2*t)^2*x.z
      +390*x.a*x.b*(μ*x.d)^2*(μ^2*t)^2- 9*x.a*(μ*x.d)*(μ*x.g)*(μ^2*t)^2
      - 9*x.b*(μ*x.d)*(μ*x.f)*(μ^2*t)^2+9/2*(μ*x.d)*(μ*x.e)*(μ^2*t)^2)
      (63/1024*x.y 30^3*x.y 29*(μ*x.d)*(μ^2*t)^2*x.z^3+609/512*x.y 30^3*x.b*(μ*x.d)*(μ^2*t)^2*x.z^3
      +1/512*x.y 30^3*(μ*x.g)*(μ^2*t)^2*x.z^3+2401/512*x.y 30^2*x.y 29*x.a*(μ*x.d)*(μ^2*t)^2*x.z^2
      - 25/768*x.y 30^2*x.y 29*(μ*x.f)*(μ^2*t)^2*x.z^2- 3/128*x.y 30^2*x.y 27*(μ*x.d)*(μ^2*t)^2*x.z^3
      +171/2*x.y 30^2*x.a*x.b*(μ*x.d)*(μ^2*t)^2*x.z^2- 51/64*x.y 30^2*x.a*(μ*x.g)*(μ^2*t)^2*x.z^2
      - 57/64*x.y 30^2*x.b*(μ*x.f)*(μ^2*t)^2*x.z^2+27/64*x.y 30^2*(μ*x.e)*(μ^2*t)^2*x.z^2
      +49/64*x.y 30*x.y 29*x.y 28*(μ*x.d)*(μ^2*t)^2*x.z
      +117/32*x.y 30*x.y 29*x.a^2*(μ*x.d)*(μ^2*t)^2*x.z- 53/64*x.y 30*x.y 29*x.a*(μ*x.f)*(μ^2*t)^2*x.z
      - 15/4*x.y 30*x.y 28*x.b*(μ*x.d)*(μ^2*t)^2*x.z- 19/4*x.y 30*x.y 27*x.a*(μ*x.d)*(μ^2*t)^2*x.z^2
      +1/24*x.y 30*x.y 27*(μ*x.f)*(μ^2*t)^2*x.z^2+9/8*x.y 30*x.y 25*(μ*x.d)*(μ^2*t)^2*x.z
      - 2067/8*x.y 30*x.a^2*x.b*(μ*x.d)*(μ^2*t)^2*x.z+27/8*x.y 30*x.a^2*(μ*x.g)*(μ^2*t)^2*x.z
      +31/8*x.y 30*x.a*x.b*(μ*x.f)*(μ^2*t)^2*x.z- 27/16*x.y 30*x.a*(μ*x.e)*(μ^2*t)^2*x.z
      - 15/4*x.y 29*x.y 28*x.a*(μ*x.d)*(μ^2*t)^2+9/8*x.y 29*x.y 26*(μ*x.d)*(μ^2*t)^2*x.z
      - 87/8*x.y 29*x.a^3*(μ*x.d)*(μ^2*t)^2- 9/8*x.y 29*x.a^2*(μ*x.f)*(μ^2*t)^2
      - 2*x.y 28*x.y 27*(μ*x.d)*(μ^2*t)^2*x.z- 285*x.y 28*x.a*x.b*(μ*x.d)*(μ^2*t)^2
      +3*x.y 28*x.a*(μ*x.g)*(μ^2*t)^2+3*x.y 28*x.b*(μ*x.f)*(μ^2*t)^2- 3/2*x.y 28*(μ*x.e)*(μ^2*t)^2
      - 9/2*x.y 27*x.a^2*(μ*x.d)*(μ^2*t)^2*x.z+x.y 27*x.a*(μ*x.f)*(μ^2*t)^2*x.z
      +3*x.y 26*x.b*(μ*x.d)*(μ^2*t)^2*x.z+3*x.y 25*x.a*(μ*x.d)*(μ^2*t)^2
      - 3/2*x.y 23*(μ*x.d)*(μ^2*t)^2*x.z- 30*x.a^3*x.b*(μ*x.d)*(μ^2*t)^2- 9*x.a^3*(μ*x.g)*(μ^2*t)^2
      +30*x.a^2*x.b*(μ*x.f)*(μ^2*t)^2+9/2*x.a^2*(μ*x.e)*(μ^2*t)^2) := by
  have k0 : v (3/8:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 8 (by decide) (by decide)
  have k1 : v (1/4:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 4 (by decide) (by decide)
  have k2 : v (1/8:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 8 (by decide) (by decide)
  have k3 : v (1/2:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 2 (by decide) (by decide)
  have k4 : v (3/4:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 4 (by decide) (by decide)
  have a1 := ((((((h.l6).mul (h.v3) h.scale (by decide) (by decide)).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0).add (((((h.l6).cross (h.v5) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a2 := (a1).add ((((((h.l6).mul (h.w3) h.scale (by decide) (by decide)).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a3 := (a2).add ((((((h.l7).mul (h.v2) h.scale (by decide) (by decide)).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a4 := (a3).add ((((((h.l7).mul (h.w2) h.scale (by decide) (by decide)).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a5 := (a4).add ((((((h.l8).mul (h.v2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k2)
  have a6 := (a5).add ((((((h.l8).mul (h.v3) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k2)
  have a7 := (a6).add ((((h.l8).mul (h.v5) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a8 := (a7).add ((((((h.l8).mul (h.w2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k3)
  have a9 := (a8).add ((((((h.l9).cross (h.v2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a10 := (a9).add ((((((h.l9).cross (h.w2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a11 := (a10).add ((((h.p9).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a12 := (a11).sub (((((((h.l6).cross (h.v2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (h.w3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a13 := (a12).sub (((((((h.l6).mul (h.v3) h.scale (by decide) (by decide)).cross (h.w2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a14 := (a13).sub ((((((h.l8).mul (h.v2) h.scale (by decide) (by decide)).mul (h.v3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k4)
  have a15 := (a14).sub ((((h.l9).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a16 := (a15).sub ((((((h.p9).cross (h.v2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a17 := (a16).sub ((((((h.p9).cross (h.w2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  apply (a17).adjust
  · ring
  · ring
  ring

#print axioms piece10x7

theorem piece10x8 [CharZero K] (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 29 (- 3/4*V 6*V 5*t^3+1/2*V 6*W 1*t^3+1/2*V 5*W 2*t^3+V 3*t^3- W 2*W 1*t^3)
      (- 7/24*x.y 30*x.y 29*(μ^2*t)^3*x.z+1/3*x.y 27*(μ^2*t)^3*x.z- 8*x.a*x.b*(μ^2*t)^3)
      (0) := by
  have k0 : v (1/2:K)=1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using rate h.scale 1 2 (by decide) (by decide)
  have k1 : v (3/4:K)=1 := by simpa only [Nat.cast_ofNat] using rate h.scale 3 4 (by decide) (by decide)
  have a1 := ((((((h.v2).mul (h.w3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0).add ((((((h.v3).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a2 := (a1).add ((((h.v5).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a3 := (a2).sub ((((((h.v2).mul (h.v3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  have a4 := (a3).sub (((((h.w2).mul (h.w3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  apply (a4).adjust
  · ring
  · ring
  ring

#print axioms piece10x8

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
