import SecondPoleLinkPeakExtraOcticNarrow
import SecondPoleLinkPeakExtraOcticFilter7

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}

theorem piece8x0 [CharZero K] (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 26 (2*L 6*V 6*s*t- 2*L 6*c*t- L 6*s^2- 2*L 4*s*t- O 8*V 6+O 6- P 8*T 8*V 6*t+P 8*T 6*t+P 8*V 6*W 0*t
      +P 8*V 6*c+P 6*V 6*s- P 6*c- P 4*s+V 6^2*W 2*s^2- 2*V 6^2*c*s- V 4*W 2*s^2+2*V 4*c*s- 3*s*t^2)
      (- 3*x.y 30*(μ*x.d)^4*(μ^2*t)*x.z+40*x.a*(μ^3*c)*(μ*x.d)^3+12*x.a*(μ*x.d)^6+24*x.a*(μ*x.d)^4*(μ^2*t)
      - 2*(μ^3*c)*(μ*x.d)^2*(μ*x.f)- 4*(μ^3*c)*(μ*x.d)*(μ^2*s)- 2*(μ^3*c)*(μ*x.f)*(μ^2*t)
      - 2/3*(μ*x.d)^5*(μ*x.f)- (μ*x.d)^4*(μ^2*s)- 4/3*(μ*x.d)^3*(μ*x.f)*(μ^2*t)
      - 6*(μ*x.d)^2*(μ^2*s)*(μ^2*t)- 3*(μ^2*s)*(μ^2*t)^2)
      (35/128*x.y 30^3*(μ^3*c)*(μ*x.d)^2*x.z^3+35/384*x.y 30^3*(μ*x.d)^5*x.z^3
      - 241/192*x.y 30^3*(μ*x.d)^3*(μ^2*t)*x.z^3+225/16*x.y 30^2*x.a*(μ^3*c)*(μ*x.d)^2*x.z^2
      +119/16*x.y 30^2*x.a*(μ*x.d)^5*x.z^2+105/8*x.y 30^2*x.a*(μ*x.d)^3*(μ^2*t)*x.z^2
      - 21/32*x.y 30^2*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z^2- 25/32*x.y 30^2*(μ^3*c)*(μ^2*s)*x.z^2
      - 85/192*x.y 30^2*(μ*x.d)^4*(μ*x.f)*x.z^2- 17/32*x.y 30^2*(μ*x.d)^3*(μ^2*s)*x.z^2
      - 15/32*x.y 30^2*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z^2- 63/32*x.y 30^2*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z^2
      - 7/8*x.y 30*x.y 28*(μ^3*c)*(μ*x.d)^2*x.z- 7/24*x.y 30*x.y 28*(μ*x.d)^5*x.z
      +53/12*x.y 30*x.y 28*(μ*x.d)^3*(μ^2*t)*x.z- 75/2*x.y 30*x.a^2*(μ^3*c)*(μ*x.d)^2*x.z
      - 73/2*x.y 30*x.a^2*(μ*x.d)^5*x.z- 25*x.y 30*x.a^2*(μ*x.d)^3*(μ^2*t)*x.z
      +1/2*x.y 30*x.a*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z+5/2*x.y 30*x.a*(μ^3*c)*(μ^2*s)*x.z
      +15/4*x.y 30*x.a*(μ*x.d)^4*(μ*x.f)*x.z+1/2*x.y 30*x.a*(μ*x.d)^3*(μ^2*s)*x.z
      - 3/2*x.y 30*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z+3/2*x.y 30*x.a*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z
      +1/8*x.y 30*(μ^3*c)*(μ*x.f)^2*x.z- 1/12*x.y 30*(μ*x.d)^3*(μ*x.f)^2*x.z
      +1/6*x.y 30*(μ*x.d)*(μ*x.f)^2*(μ^2*t)*x.z+1/4*x.y 30*(μ*x.d)*(μ^2*s)^2*x.z
      +1/2*x.y 30*(μ*x.f)*(μ^2*s)*(μ^2*t)*x.z- 45*x.y 28*x.a*(μ^3*c)*(μ*x.d)^2
      - 19*x.y 28*x.a*(μ*x.d)^5- 30*x.y 28*x.a*(μ*x.d)^3*(μ^2*t)+2*x.y 28*(μ^3*c)*(μ*x.d)*(μ*x.f)
      +2*x.y 28*(μ^3*c)*(μ^2*s)+x.y 28*(μ*x.d)^4*(μ*x.f)+x.y 28*(μ*x.d)^3*(μ^2*s)
      +x.y 28*(μ*x.d)^2*(μ*x.f)*(μ^2*t)+6*x.y 28*(μ*x.d)*(μ^2*s)*(μ^2*t)+x.y 26*(μ^3*c)*(μ*x.d)^2*x.z
      +1/3*x.y 26*(μ*x.d)^5*x.z- 4/3*x.y 26*(μ*x.d)^3*(μ^2*t)*x.z- 100*x.a^3*(μ^3*c)*(μ*x.d)^2
      +1868/3*x.a^3*(μ*x.d)^5- 248/3*x.a^3*(μ*x.d)^3*(μ^2*t)+6*x.a^2*(μ^3*c)*(μ*x.d)*(μ*x.f)
      - 2*x.a^2*(μ^3*c)*(μ^2*s)- 421/3*x.a^2*(μ*x.d)^4*(μ*x.f)- 130*x.a^2*(μ*x.d)^3*(μ^2*s)
      +42*x.a^2*(μ*x.d)^2*(μ*x.f)*(μ^2*t)+18*x.a^2*(μ*x.d)*(μ^2*s)*(μ^2*t)+1/3*x.a*(μ^3*c)*(μ*x.f)^2
      +10*x.a*(μ*x.d)^3*(μ*x.f)^2+24*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*s)- 4*x.a*(μ*x.d)*(μ*x.f)^2*(μ^2*t)
      +6*x.a*(μ*x.d)*(μ^2*s)^2- 4*x.a*(μ*x.f)*(μ^2*s)*(μ^2*t)- 2/9*(μ*x.d)^2*(μ*x.f)^3
      - (μ*x.d)*(μ*x.f)^2*(μ^2*s)+1/9*(μ*x.f)^3*(μ^2*t)- (μ*x.f)*(μ^2*s)^2) := by
  have k0 : v 2=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 2 (by decide)
  have k1 : v 3=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 3 (by decide)
  have a1 := (((((h.l6).cross (h.v2) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0).add (lowero26 l h)
  have a2 := (a1).add (((h.p12).mul (h.t6) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a3 := (a2).add ((((h.p12).mul (h.v2) h.scale (by decide) (by decide)).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a4 := (a3).add (((h.p12).mul (h.v2) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide))
  have a5 := (a4).add (((h.p14).cross (h.v2) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide))
  have a6 := (a5).add (((((h.v2).cross (h.v2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide))
  have a7 := (a6).add ((((h.v4).mul (b.c12) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k0)
  have a8 := (a7).sub ((((h.l6).mul (b.c12) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a9 := (a8).sub (((h.l6).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide))
  have a10 := (a9).sub ((((h.l8).mul (b.s10) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  have a11 := (a10).sub ((lowero24 l h).mul (h.v2) h.scale (by decide) (by decide))
  have a12 := (a11).sub ((((h.p12).mul (h.t4) h.scale (by decide) (by decide)).mul (h.v2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a13 := (a12).sub ((h.p14).mul (b.c12) h.scale (by decide) (by decide))
  have a14 := (a13).sub ((h.p16).mul (b.s10) h.scale (by decide) (by decide))
  have a15 := (a14).sub (((((h.v2).cross (h.v2) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide)).times k0)
  have a16 := (a15).sub ((((h.v4).mul (h.w2) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide))
  have a17 := (a16).sub ((((b.s10).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k1)
  apply (a17).adjust
  · ring
  · ring
  ring

#print axioms piece8x0

theorem piece8x1 [CharZero K] (a : Final.Tail T V P Q) (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 26 (- L 2*t^2+L 6*V 6*W 2*t^2- L 6*W 0*t^2+L 4*V 6*t^2- L 4*W 2*t^2+P 6*V 6*W 2*t- P 6*W 0*t+P 4*V 6*t
      - P 4*W 2*t- P 2*t+V 6*t^3- 2*W 2*t^3)
      (3*x.y 30*(μ*x.d)^4*(μ^2*t)*x.z+32*x.a*(μ*x.d)^4*(μ^2*t)+36*x.a*(μ*x.d)^2*(μ^2*t)^2- 8*x.a*(μ^2*t)^3
      - 4/3*(μ*x.d)^3*(μ*x.f)*(μ^2*t)- 6*(μ*x.d)*(μ*x.f)*(μ^2*t)^2)
      (311/192*x.y 30^3*(μ*x.d)^3*(μ^2*t)*x.z^3+35/128*x.y 30^3*(μ*x.d)*(μ^2*t)^2*x.z^3
      +109/8*x.y 30^2*x.a*(μ*x.d)^3*(μ^2*t)*x.z^2+99/16*x.y 30^2*x.a*(μ*x.d)*(μ^2*t)^2*x.z^2
      - 23/32*x.y 30^2*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z^2- 35/64*x.y 30^2*(μ*x.f)*(μ^2*t)^2*x.z^2
      - 67/12*x.y 30*x.y 28*(μ*x.d)^3*(μ^2*t)*x.z- 7/8*x.y 30*x.y 28*(μ*x.d)*(μ^2*t)^2*x.z
      +7*x.y 30*x.a^2*(μ*x.d)^3*(μ^2*t)*x.z- 63/2*x.y 30*x.a^2*(μ*x.d)*(μ^2*t)^2*x.z
      - 11/2*x.y 30*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z+11/4*x.y 30*x.a*(μ*x.f)*(μ^2*t)^2*x.z
      +1/3*x.y 30*(μ*x.d)*(μ*x.f)^2*(μ^2*t)*x.z- 62*x.y 28*x.a*(μ*x.d)^3*(μ^2*t)
      - 21*x.y 28*x.a*(μ*x.d)*(μ^2*t)^2+3*x.y 28*(μ*x.d)^2*(μ*x.f)*(μ^2*t)+2*x.y 28*(μ*x.f)*(μ^2*t)^2
      +8/3*x.y 26*(μ*x.d)^3*(μ^2*t)*x.z+x.y 26*(μ*x.d)*(μ^2*t)^2*x.z- 920/3*x.a^3*(μ*x.d)^3*(μ^2*t)
      - 28*x.a^3*(μ*x.d)*(μ^2*t)^2+26*x.a^2*(μ*x.d)^2*(μ*x.f)*(μ^2*t)- 3*x.a^2*(μ*x.f)*(μ^2*t)^2
      +1/27*(μ*x.f)^3*(μ^2*t)) := by
  have k0 : v 2=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 2 (by decide)
  have a1 := (((((h.l6).cross (h.v2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).add ((((h.l8).mul (h.v2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a2 := (a1).add ((((h.p14).cross (h.v2) h.scale (by decide) (by decide)).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a3 := (a2).add (((h.p16).mul (h.v2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a4 := (a3).add ((((h.v2).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a5 := (a4).sub (((h.l10).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a6 := (a5).sub ((((h.l6).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a7 := (a6).sub ((((h.l8).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a8 := (a7).sub (((h.p14).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a9 := (a8).sub (((h.p16).mul (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a10 := (a9).sub ((tailp18 a l h).mul (b.t8) h.scale (by decide) (by decide))
  have a11 := (a10).sub (((((h.w2).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide)).times k0)
  apply (a11).adjust
  · ring
  · ring
  ring

#print axioms piece8x1

def main8 (x : Upper.Raw K) (μ t c s _r : K) := 40*x.a*(μ^3*c)*(μ*x.d)^3+12*x.a*(μ*x.d)^6+56*x.a*(μ*x.d)^4*(μ^2*t)+36*x.a*(μ*x.d)^2*(μ^2*t)^2
      - 8*x.a*(μ^2*t)^3- 2*(μ^3*c)*(μ*x.d)^2*(μ*x.f)- 4*(μ^3*c)*(μ*x.d)*(μ^2*s)
      - 2*(μ^3*c)*(μ*x.f)*(μ^2*t)- 2/3*(μ*x.d)^5*(μ*x.f)- (μ*x.d)^4*(μ^2*s)
      - 8/3*(μ*x.d)^3*(μ*x.f)*(μ^2*t)- 6*(μ*x.d)^2*(μ^2*s)*(μ^2*t)- 6*(μ*x.d)*(μ*x.f)*(μ^2*t)^2
      - 3*(μ^2*s)*(μ^2*t)^2
def corr8 (x : Upper.Raw K) (μ t c s _r : K) := 35/128*x.y 30^3*(μ^3*c)*(μ*x.d)^2*x.z^3+35/384*x.y 30^3*(μ*x.d)^5*x.z^3
      +35/96*x.y 30^3*(μ*x.d)^3*(μ^2*t)*x.z^3+35/128*x.y 30^3*(μ*x.d)*(μ^2*t)^2*x.z^3
      +225/16*x.y 30^2*x.a*(μ^3*c)*(μ*x.d)^2*x.z^2+119/16*x.y 30^2*x.a*(μ*x.d)^5*x.z^2
      +107/4*x.y 30^2*x.a*(μ*x.d)^3*(μ^2*t)*x.z^2+99/16*x.y 30^2*x.a*(μ*x.d)*(μ^2*t)^2*x.z^2
      - 21/32*x.y 30^2*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z^2- 25/32*x.y 30^2*(μ^3*c)*(μ^2*s)*x.z^2
      - 85/192*x.y 30^2*(μ*x.d)^4*(μ*x.f)*x.z^2- 17/32*x.y 30^2*(μ*x.d)^3*(μ^2*s)*x.z^2
      - 19/16*x.y 30^2*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z^2- 63/32*x.y 30^2*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z^2
      - 35/64*x.y 30^2*(μ*x.f)*(μ^2*t)^2*x.z^2- 7/8*x.y 30*x.y 28*(μ^3*c)*(μ*x.d)^2*x.z
      - 7/24*x.y 30*x.y 28*(μ*x.d)^5*x.z- 7/6*x.y 30*x.y 28*(μ*x.d)^3*(μ^2*t)*x.z
      - 7/8*x.y 30*x.y 28*(μ*x.d)*(μ^2*t)^2*x.z- 75/2*x.y 30*x.a^2*(μ^3*c)*(μ*x.d)^2*x.z
      - 73/2*x.y 30*x.a^2*(μ*x.d)^5*x.z- 18*x.y 30*x.a^2*(μ*x.d)^3*(μ^2*t)*x.z
      - 63/2*x.y 30*x.a^2*(μ*x.d)*(μ^2*t)^2*x.z+1/2*x.y 30*x.a*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z
      +5/2*x.y 30*x.a*(μ^3*c)*(μ^2*s)*x.z+15/4*x.y 30*x.a*(μ*x.d)^4*(μ*x.f)*x.z
      +1/2*x.y 30*x.a*(μ*x.d)^3*(μ^2*s)*x.z- 7*x.y 30*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z
      +3/2*x.y 30*x.a*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z+11/4*x.y 30*x.a*(μ*x.f)*(μ^2*t)^2*x.z
      +1/8*x.y 30*(μ^3*c)*(μ*x.f)^2*x.z- 1/12*x.y 30*(μ*x.d)^3*(μ*x.f)^2*x.z
      +1/2*x.y 30*(μ*x.d)*(μ*x.f)^2*(μ^2*t)*x.z+1/4*x.y 30*(μ*x.d)*(μ^2*s)^2*x.z
      +1/2*x.y 30*(μ*x.f)*(μ^2*s)*(μ^2*t)*x.z- 45*x.y 28*x.a*(μ^3*c)*(μ*x.d)^2
      - 19*x.y 28*x.a*(μ*x.d)^5- 92*x.y 28*x.a*(μ*x.d)^3*(μ^2*t)- 21*x.y 28*x.a*(μ*x.d)*(μ^2*t)^2
      +2*x.y 28*(μ^3*c)*(μ*x.d)*(μ*x.f)+2*x.y 28*(μ^3*c)*(μ^2*s)+x.y 28*(μ*x.d)^4*(μ*x.f)
      +x.y 28*(μ*x.d)^3*(μ^2*s)+4*x.y 28*(μ*x.d)^2*(μ*x.f)*(μ^2*t)+6*x.y 28*(μ*x.d)*(μ^2*s)*(μ^2*t)
      +2*x.y 28*(μ*x.f)*(μ^2*t)^2+x.y 26*(μ^3*c)*(μ*x.d)^2*x.z+1/3*x.y 26*(μ*x.d)^5*x.z
      +4/3*x.y 26*(μ*x.d)^3*(μ^2*t)*x.z+x.y 26*(μ*x.d)*(μ^2*t)^2*x.z- 100*x.a^3*(μ^3*c)*(μ*x.d)^2
      +1868/3*x.a^3*(μ*x.d)^5- 1168/3*x.a^3*(μ*x.d)^3*(μ^2*t)- 28*x.a^3*(μ*x.d)*(μ^2*t)^2
      +6*x.a^2*(μ^3*c)*(μ*x.d)*(μ*x.f)- 2*x.a^2*(μ^3*c)*(μ^2*s)- 421/3*x.a^2*(μ*x.d)^4*(μ*x.f)
      - 130*x.a^2*(μ*x.d)^3*(μ^2*s)+68*x.a^2*(μ*x.d)^2*(μ*x.f)*(μ^2*t)
      +18*x.a^2*(μ*x.d)*(μ^2*s)*(μ^2*t)- 3*x.a^2*(μ*x.f)*(μ^2*t)^2+1/3*x.a*(μ^3*c)*(μ*x.f)^2
      +10*x.a*(μ*x.d)^3*(μ*x.f)^2+24*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*s)- 4*x.a*(μ*x.d)*(μ*x.f)^2*(μ^2*t)
      +6*x.a*(μ*x.d)*(μ^2*s)^2- 4*x.a*(μ*x.f)*(μ^2*s)*(μ^2*t)- 2/9*(μ*x.d)^2*(μ*x.f)^3
      - (μ*x.d)*(μ*x.f)^2*(μ^2*s)+4/27*(μ*x.f)^3*(μ^2*t)- (μ*x.f)*(μ^2*s)^2

theorem generic8 [CharZero K] (a : Final.Tail T V P Q) (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 26 (Final.row6 T V W P L O t c s) (main8 x μ t c s r) (corr8 x μ t c s r) := by
  apply ((piece8x0 l h b).add (piece8x1 a l h b)).adjust
  · unfold Final.row6
    unfold Final.termO6 Final.termT6 Final.termD6 Final.termC6 Final.termU6 Final.termS6 Final.termM6 Final.termB6 Final.termL6 Final.termG6
    ring
  · unfold main8
    ring
  unfold corr8
  ring

#print axioms generic8

theorem physical8 [CharZero K] (d : Lower Y T V W P L O t c s r) (a : Final.Tail T V P Q) (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 26 0 (main8 x μ t c s r) (corr8 x μ t c s r) := by
  have p := generic8 a l h b
  rwa [d.eighth] at p

#print axioms main8
#print axioms corr8
#print axioms physical8

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}
variable {A B : Γ}
def err8g0 (x : Upper.Raw K) (μ t c s _r : K) :=
  x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ^3*c)*(μ*x.d)*(μ*x.d)*(35/128)
    +x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(35/384)
    +x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(35/96)
    +x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*(μ^2*t)*(35/128)
    +x.a*x.y 30*x.y 30*(μ^3*c)*(μ*x.d)*(μ*x.d)*x.z*x.z*(225/16)
    +x.a*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(119/16)
    +x.a*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*x.z*x.z*(107/4)
    +x.a*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*(μ^2*t)*x.z*x.z*(99/16)
    -x.a*x.y 28*(μ^3*c)*(μ*x.d)*(μ*x.d)*(45)
    -x.a*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(19)
    -x.a*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(92)
    -x.a*x.y 28*(μ*x.d)*(μ^2*t)*(μ^2*t)*(21)
    -(μ*x.f)*x.y 30*x.y 30*(μ^3*c)*(μ*x.d)*x.z*x.z*(21/32)
    -(μ*x.f)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(85/192)
    -(μ*x.f)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*x.z*x.z*(19/16)
    -(μ*x.f)*x.y 30*x.y 30*(μ^2*t)*(μ^2*t)*x.z*x.z*(35/64)
    +(μ*x.f)*x.y 28*(μ^3*c)*(μ*x.d)*(2)
    +(μ*x.f)*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)
    +(μ*x.f)*x.y 28*(μ*x.d)*(μ*x.d)*(μ^2*t)*(4)
    +(μ*x.f)*x.y 28*(μ^2*t)*(μ^2*t)*(2)
    -(μ^2*s)*x.y 30*x.y 30*(μ^3*c)*x.z*x.z*(25/32)
    -(μ^2*s)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(17/32)
    -(μ^2*s)*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*x.z*x.z*(63/32)
    +(μ^2*s)*x.y 28*(μ^3*c)*(2)

theorem small8g0At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*A) (err8g0 x μ t c s r) := by
  have x0 := ((((Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.a03 (by ac_rfl)
  have h0 : v (35/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 128 (by decide) (by decide)
  have h1 : v (35/384:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 384 (by decide) (by decide)
  have h2 : v (35/96:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 96 (by decide) (by decide)
  have x1 := (h.a).tiny w.a1 (by ac_rfl)
  have h3 : v (225/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 225 16 (by decide) (by decide)
  have h4 : v (119/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 119 16 (by decide) (by decide)
  have h5 : v (107/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 107 4 (by decide) (by decide)
  have h6 : v (99/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 99 16 (by decide) (by decide)
  have h7 : v 45≤1 := by simpa only [Nat.cast_ofNat] using (h.num 45 (by decide)).le
  have h8 : v 19≤1 := by simpa only [Nat.cast_ofNat] using (h.num 19 (by decide)).le
  have h9 : v 92≤1 := by simpa only [Nat.cast_ofNat] using (h.num 92 (by decide)).le
  have h10 : v 21≤1 := by simpa only [Nat.cast_ofNat] using (h.num 21 (by decide)).le
  have x2 := (h.f).tiny w.a1 (by ac_rfl)
  have h11 : v (21/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  have h12 : v (85/192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 85 192 (by decide) (by decide)
  have h13 : v (19/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 19 16 (by decide) (by decide)
  have h14 : v (35/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 64 (by decide) (by decide)
  have h15 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have h16 : v 4≤1 := by simpa only [Nat.cast_ofNat] using (h.num 4 (by decide)).le
  have x3 := (h.s).tiny w.a1 (by ac_rfl)
  have h17 : v (25/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 25 32 (by decide) (by decide)
  have h18 : v (17/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 17 32 (by decide) (by decide)
  have h19 : v (63/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 63 32 (by decide) (by decide)
  unfold err8g0
  exact ((((((((((((((((((((((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.c).shrink w.d w.pos).right h.d).right h0).add
    ((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).shrink w.d w.pos).right h.d).right h.d).right h.d).right h.d).right h1)).add
    (((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).shrink w.d w.pos).right h.d).right h.d).right h.t).right h2)).add
    ((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).shrink w.d w.pos).right h.t).right h.t).right h0)).add
    (((((((((x1).right (h.label 30)).right (h.label 30)).right h.c).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h3)).add
    (((((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h4)).add
    ((((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h5)).add
    (((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.t).right h.t).right h.cond.label.le).right h.cond.label.le).right h6)).sub
    ((((((x1).right (h.label 28)).right h.c).right h.d).right h.d).right h7)).sub
    ((((((((x1).right (h.label 28)).right h.d).right h.d).right h.d).right h.d).right h.d).right h8)).sub
    (((((((x1).right (h.label 28)).right h.d).right h.d).right h.d).right h.t).right h9)).sub
    ((((((x1).right (h.label 28)).right h.d).right h.t).right h.t).right h10)).sub
    ((((((((x2).right (h.label 30)).right (h.label 30)).right h.c).right h.d).right h.cond.label.le).right h.cond.label.le).right h11)).sub
    ((((((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h12)).sub
    (((((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h13)).sub
    ((((((((x2).right (h.label 30)).right (h.label 30)).right h.t).right h.t).right h.cond.label.le).right h.cond.label.le).right h14)).add
    (((((x2).right (h.label 28)).right h.c).right h.d).right h15)).add
    ((((((x2).right (h.label 28)).right h.d).right h.d).right h.d).right h.d)).add
    ((((((x2).right (h.label 28)).right h.d).right h.d).right h.t).right h16)).add
    (((((x2).right (h.label 28)).right h.t).right h.t).right h15)).sub
    (((((((x3).right (h.label 30)).right (h.label 30)).right h.c).right h.cond.label.le).right h.cond.label.le).right h17)).sub
    (((((((((x3).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h18)).sub
    ((((((((x3).right (h.label 30)).right (h.label 30)).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h19)).add
    ((((x3).right (h.label 28)).right h.c).right h15)

#print axioms small8g0At

theorem small8g0 (h : Radius v μ A B x t c s r) :
    Tiny v μ A (err8g0 x μ t c s r) := by
  simpa only [one_mul] using small8g0At h h.whole

#print axioms err8g0
#print axioms small8g0

def err8g1 (x : Upper.Raw K) (μ t c s _r : K) :=
  (μ^2*s)*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)
    +(μ^2*s)*x.y 28*(μ*x.d)*(μ^2*t)*(6)
    -x.a*x.a*x.z*x.y 30*(μ^3*c)*(μ*x.d)*(μ*x.d)*(75/2)
    -x.a*x.a*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(73/2)
    -x.a*x.a*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(18)
    -x.a*x.a*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(μ^2*t)*(63/2)
    +x.a*(μ*x.f)*x.z*x.y 30*(μ^3*c)*(μ*x.d)*(1/2)
    +x.a*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(15/4)
    -x.a*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*(7)
    +x.a*(μ*x.f)*x.z*x.y 30*(μ^2*t)*(μ^2*t)*(11/4)
    +x.a*(μ^2*s)*x.z*x.y 30*(μ^3*c)*(5/2)
    +x.a*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/2)
    +x.a*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(3/2)
    +(μ*x.f)*(μ*x.f)*x.z*x.y 30*(μ^3*c)*(1/8)
    -(μ*x.f)*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/12)
    +(μ*x.f)*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(1/2)
    +(μ*x.f)*(μ^2*s)*x.z*x.y 30*(μ^2*t)*(1/2)
    +(μ^2*s)*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(1/4)
    -x.a*x.a*x.a*(μ^3*c)*(μ*x.d)*(μ*x.d)*(100)
    +x.a*x.a*x.a*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1868/3)
    -x.a*x.a*x.a*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(1168/3)
    -x.a*x.a*x.a*(μ*x.d)*(μ^2*t)*(μ^2*t)*(28)
    +x.a*x.a*(μ*x.f)*(μ^3*c)*(μ*x.d)*(6)
    -x.a*x.a*(μ*x.f)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(421/3)

theorem small8g1At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*A) (err8g1 x μ t c s r) := by
  have x0 := (h.s).tiny w.a1 (by ac_rfl)
  have h0 : v 6≤1 := by simpa only [Nat.cast_ofNat] using (h.num 6 (by decide)).le
  have x1 := (((h.a).mul h.a).mul (Radius.z v x)).tiny w.a21 (by ac_rfl)
  have h1 : v (75/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 75 2 (by decide) (by decide)
  have h2 : v (73/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 73 2 (by decide) (by decide)
  have h3 : v 18≤1 := by simpa only [Nat.cast_ofNat] using (h.num 18 (by decide)).le
  have h4 : v (63/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 63 2 (by decide) (by decide)
  have x2 := (((h.a).mul h.f).mul (Radius.z v x)).tiny w.a21 (by ac_rfl)
  have h5 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 2 (by decide) (by decide)
  have h6 : v (15/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 15 4 (by decide) (by decide)
  have h7 : v 7≤1 := by simpa only [Nat.cast_ofNat] using (h.num 7 (by decide)).le
  have h8 : v (11/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 11 4 (by decide) (by decide)
  have x3 := (((h.a).mul h.s).mul (Radius.z v x)).tiny w.a21 (by ac_rfl)
  have h9 : v (5/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 2 (by decide) (by decide)
  have h10 : v (3/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have x4 := (((h.f).mul h.f).mul (Radius.z v x)).tiny w.a21 (by ac_rfl)
  have h11 : v (1/8:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 8 (by decide) (by decide)
  have h12 : v (1/12:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 12 (by decide) (by decide)
  have x5 := (((h.f).mul h.s).mul (Radius.z v x)).tiny w.a21 (by ac_rfl)
  have x6 := (((h.s).mul h.s).mul (Radius.z v x)).tiny w.a21 (by ac_rfl)
  have h13 : v (1/4:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 4 (by decide) (by decide)
  have x7 := (((h.a).mul h.a).mul h.a).tiny w.a3 (by ac_rfl)
  have h14 : v 100≤1 := by simpa only [Nat.cast_ofNat] using (h.num 100 (by decide)).le
  have h15 : v (1868/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 1868 3 (by decide) (by decide)
  have h16 : v (1168/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 1168 3 (by decide) (by decide)
  have h17 : v 28≤1 := by simpa only [Nat.cast_ofNat] using (h.num 28 (by decide)).le
  have x8 := (((h.a).mul h.a).mul h.f).tiny w.a3 (by ac_rfl)
  have h18 : v (421/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 421 3 (by decide) (by decide)
  unfold err8g1
  exact (((((((((((((((((((((((((((x0).right (h.label 28)).right h.d).right h.d).right h.d).add
    (((((x0).right (h.label 28)).right h.d).right h.t).right h0)).sub
    ((((((x1).right (h.label 30)).right h.c).right h.d).right h.d).right h1)).sub
    ((((((((x1).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h.d).right h2)).sub
    (((((((x1).right (h.label 30)).right h.d).right h.d).right h.d).right h.t).right h3)).sub
    ((((((x1).right (h.label 30)).right h.d).right h.t).right h.t).right h4)).add
    (((((x2).right (h.label 30)).right h.c).right h.d).right h5)).add
    (((((((x2).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h6)).sub
    ((((((x2).right (h.label 30)).right h.d).right h.d).right h.t).right h7)).add
    (((((x2).right (h.label 30)).right h.t).right h.t).right h8)).add
    ((((x3).right (h.label 30)).right h.c).right h9)).add
    ((((((x3).right (h.label 30)).right h.d).right h.d).right h.d).right h5)).add
    (((((x3).right (h.label 30)).right h.d).right h.t).right h10)).add
    ((((x4).right (h.label 30)).right h.c).right h11)).sub
    ((((((x4).right (h.label 30)).right h.d).right h.d).right h.d).right h12)).add
    (((((x4).right (h.label 30)).right h.d).right h.t).right h5)).add
    ((((x5).right (h.label 30)).right h.t).right h5)).add
    ((((x6).right (h.label 30)).right h.d).right h13)).sub
    (((((x7).right h.c).right h.d).right h.d).right h14)).add
    (((((((x7).right h.d).right h.d).right h.d).right h.d).right h.d).right h15)).sub
    ((((((x7).right h.d).right h.d).right h.d).right h.t).right h16)).sub
    (((((x7).right h.d).right h.t).right h.t).right h17)).add
    ((((x8).right h.c).right h.d).right h0)).sub
    ((((((x8).right h.d).right h.d).right h.d).right h.d).right h18)

#print axioms small8g1At

theorem small8g1 (h : Radius v μ A B x t c s r) :
    Tiny v μ A (err8g1 x μ t c s r) := by
  simpa only [one_mul] using small8g1At h h.whole

#print axioms err8g1
#print axioms small8g1

def err8g2 (x : Upper.Raw K) (μ t c s _r : K) :=
  x.a*x.a*(μ*x.f)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(68)
    -x.a*x.a*(μ*x.f)*(μ^2*t)*(μ^2*t)*(3)
    -x.a*x.a*(μ^2*s)*(μ^3*c)*(2)
    -x.a*x.a*(μ^2*s)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(130)
    +x.a*x.a*(μ^2*s)*(μ*x.d)*(μ^2*t)*(18)
    +x.a*(μ*x.f)*(μ*x.f)*(μ^3*c)*(1/3)
    +x.a*(μ*x.f)*(μ*x.f)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(10)
    -x.a*(μ*x.f)*(μ*x.f)*(μ*x.d)*(μ^2*t)*(4)
    +x.a*(μ*x.f)*(μ^2*s)*(μ*x.d)*(μ*x.d)*(24)
    -x.a*(μ*x.f)*(μ^2*s)*(μ^2*t)*(4)
    +x.a*(μ^2*s)*(μ^2*s)*(μ*x.d)*(6)
    -(μ*x.f)*(μ*x.f)*(μ*x.f)*(μ*x.d)*(μ*x.d)*(2/9)
    +(μ*x.f)*(μ*x.f)*(μ*x.f)*(μ^2*t)*(4/27)
    -(μ*x.f)*(μ*x.f)*(μ^2*s)*(μ*x.d)
    -(μ*x.f)*(μ^2*s)*(μ^2*s)

theorem small8g2At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*A) (err8g2 x μ t c s r) := by
  have x0 := (((h.a).mul h.a).mul h.f).tiny w.a3 (by ac_rfl)
  have h0 : v 68≤1 := by simpa only [Nat.cast_ofNat] using (h.num 68 (by decide)).le
  have h1 : v 3≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3 (by decide)).le
  have x1 := (((h.a).mul h.a).mul h.s).tiny w.a3 (by ac_rfl)
  have h2 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have h3 : v 130≤1 := by simpa only [Nat.cast_ofNat] using (h.num 130 (by decide)).le
  have h4 : v 18≤1 := by simpa only [Nat.cast_ofNat] using (h.num 18 (by decide)).le
  have x2 := (((h.a).mul h.f).mul h.f).tiny w.a3 (by ac_rfl)
  have h5 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 3 (by decide) (by decide)
  have h6 : v 10≤1 := by simpa only [Nat.cast_ofNat] using (h.num 10 (by decide)).le
  have h7 : v 4≤1 := by simpa only [Nat.cast_ofNat] using (h.num 4 (by decide)).le
  have x3 := (((h.a).mul h.f).mul h.s).tiny w.a3 (by ac_rfl)
  have h8 : v 24≤1 := by simpa only [Nat.cast_ofNat] using (h.num 24 (by decide)).le
  have x4 := (((h.a).mul h.s).mul h.s).tiny w.a3 (by ac_rfl)
  have h9 : v 6≤1 := by simpa only [Nat.cast_ofNat] using (h.num 6 (by decide)).le
  have x5 := (((h.f).mul h.f).mul h.f).tiny w.a3 (by ac_rfl)
  have h10 : v (2/9:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2 9 (by decide) (by decide)
  have h11 : v (4/27:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 4 27 (by decide) (by decide)
  have x6 := (((h.f).mul h.f).mul h.s).tiny w.a3 (by ac_rfl)
  have x7 := (((h.f).mul h.s).mul h.s).tiny w.a3 (by ac_rfl)
  unfold err8g2
  exact ((((((((((((((((((x0).right h.d).right h.d).right h.t).right h0).sub
    ((((x0).right h.t).right h.t).right h1)).sub
    (((x1).right h.c).right h2)).sub
    (((((x1).right h.d).right h.d).right h.d).right h3)).add
    ((((x1).right h.d).right h.t).right h4)).add
    (((x2).right h.c).right h5)).add
    (((((x2).right h.d).right h.d).right h.d).right h6)).sub
    ((((x2).right h.d).right h.t).right h7)).add
    ((((x3).right h.d).right h.d).right h8)).sub
    (((x3).right h.t).right h7)).add
    (((x4).right h.d).right h9)).sub
    ((((x5).right h.d).right h.d).right h10)).add
    (((x5).right h.t).right h11)).sub
    ((x6).right h.d)).sub
    (x7)

#print axioms small8g2At

theorem small8g2 (h : Radius v μ A B x t c s r) :
    Tiny v μ A (err8g2 x μ t c s r) := by
  simpa only [one_mul] using small8g2At h h.whole

#print axioms err8g2
#print axioms small8g2
def keep8 (x : Upper.Raw K) (μ t c _s _r : K) :=
  - 7/8*x.y 30*x.y 28*(μ^3*c)*(μ*x.d)^2*x.z- 7/24*x.y 30*x.y 28*(μ*x.d)^5*x.z
      - 7/6*x.y 30*x.y 28*(μ*x.d)^3*(μ^2*t)*x.z- 7/8*x.y 30*x.y 28*(μ*x.d)*(μ^2*t)^2*x.z
      +x.y 26*(μ^3*c)*(μ*x.d)^2*x.z+1/3*x.y 26*(μ*x.d)^5*x.z+4/3*x.y 26*(μ*x.d)^3*(μ^2*t)*x.z
      +x.y 26*(μ*x.d)*(μ^2*t)^2*x.z

theorem filter8At [CharZero K] {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*A) (corr8 x μ t c s r-keep8 x μ t c s r) := by
  rw [show corr8 x μ t c s r-keep8 x μ t c s r=
      err8g0 x μ t c s r+err8g1 x μ t c s r+err8g2 x μ t c s r by
        unfold corr8 keep8 err8g0 err8g1 err8g2
        ring]
  exact ((small8g0At h w).add (small8g1At h w)).add (small8g2At h w)

#print axioms filter8At

theorem filter8 [CharZero K] (h : Radius v μ A B x t c s r) :
    Tiny v μ A (corr8 x μ t c s r-keep8 x μ t c s r) := by
  simpa only [one_mul] using filter8At h h.whole

#print axioms keep8
#print axioms filter8

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}

theorem clear7 [CharZero K] (x : Upper.Raw K) (μ t c s r A B : K)
    (ha : A≠0) (hb : B≠0) :
    value7 (sample x μ t c s r A B)=
      18*((main7 x μ t c s r+μ*keep7 x μ t c s r)/(A*B)) := by
  simp only [value7,sample,main7,keep7]
  field_simp
  ring

theorem limit7 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B)
    (d : Lower Y T V W P L O t c s r)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) : v (value7 (sample x μ t c s r A B))<1 := by
  have p := physical7 d l h b
  have e := Radius.both p ab rfl (filter7 k)
  have hp : 0<v (A*B) := pos_of_ne_zero ((_root_.map_ne_zero v).mpr (mul_ne_zero ha hb))
  have scalar : v 18=1 := by simpa only [Nat.cast_ofNat] using k.num 18 (by decide)
  rw [clear7 x μ t c s r A B ha hb,map_mul,map_div₀,scalar,one_mul,div_lt_one₀ hp,map_mul]
  exact e

#print axioms clear7
#print axioms limit7

theorem clear8 [CharZero K] (x : Upper.Raw K) (μ t c s r A B : K)
    (ha : A≠0) (_hb : B≠0) :
    value8 (sample x μ t c s r A B)=
      3*((main8 x μ t c s r+μ*keep8 x μ t c s r)/A) := by
  simp only [value8,sample,main8,keep8]
  field_simp
  ring

theorem limit8 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (hj : v B≤J)
    (d : Lower Y T V W P L O t c s r) (a : Final.Tail T V P Q)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) : v (value8 (sample x μ t c s r A B))<1 := by
  have p := physical8 d a l h b
  have e := k.first p ab rfl hj (filter8 k)
  have hp : 0<v A := pos_of_ne_zero ((_root_.map_ne_zero v).mpr ha)
  have scalar : v 3=1 := by simpa only [Nat.cast_ofNat] using k.num 3 (by decide)
  rw [clear8 x μ t c s r A B ha hb,map_mul,map_div₀,scalar,one_mul,div_lt_one₀ hp]
  exact e

#print axioms clear8
#print axioms limit8

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
