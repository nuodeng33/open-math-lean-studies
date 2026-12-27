import SecondPoleLinkPeakExtraOcticRow10Group2
import SecondPoleLinkPeakExtraOcticFilter10Part2
import SecondPoleLinkPeakExtraOcticNarrow
import SecondPoleLinkPeakExtraOcticFilter9

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}

def main10 (x : Upper.Raw K) (μ t c s r : K) := 35/24*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)^3*x.z- 7/4*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)*(μ^2*t)*x.z
      +7/24*x.y 30*x.y 29*(μ*x.d)^6*x.z+35/12*x.y 30*x.y 29*(μ*x.d)^4*(μ^2*t)*x.z
      - 7/2*x.y 30*x.y 29*(μ*x.d)^2*(μ^2*t)^2*x.z- 7/24*x.y 30*x.y 29*(μ^2*t)^3*x.z
      - 5/3*x.y 27*(μ^3*c)*(μ*x.d)^3*x.z+2*x.y 27*(μ^3*c)*(μ*x.d)*(μ^2*t)*x.z
      - 1/3*x.y 27*(μ*x.d)^6*x.z- 10/3*x.y 27*(μ*x.d)^4*(μ^2*t)*x.z+4*x.y 27*(μ*x.d)^2*(μ^2*t)^2*x.z
      +1/3*x.y 27*(μ^2*t)^3*x.z- 600*x.a*x.b*(μ^3*c)*(μ*x.d)^3+240*x.a*x.b*(μ^3*c)*(μ*x.d)*(μ^2*t)
      +512*x.a*x.b*(μ*x.d)^6- 1984*x.a*x.b*(μ*x.d)^4*(μ^2*t)+696*x.a*x.b*(μ*x.d)^2*(μ^2*t)^2
      - 8*x.a*x.b*(μ^2*t)^3+34*x.a*(μ^3*c)*(μ*x.d)^2*(μ*x.g)+20*x.a*(μ^3*c)*(μ*x.d)*(μ^2*r)
      - 6*x.a*(μ^3*c)*(μ*x.g)*(μ^2*t)- 42*x.a*(μ*x.d)^5*(μ*x.g)- 59*x.a*(μ*x.d)^4*(μ^2*r)
      +112*x.a*(μ*x.d)^3*(μ*x.g)*(μ^2*t)+102*x.a*(μ*x.d)^2*(μ^2*r)*(μ^2*t)
      - 18*x.a*(μ*x.d)*(μ*x.g)*(μ^2*t)^2- 9*x.a*(μ^2*r)*(μ^2*t)^2+34*x.b*(μ^3*c)*(μ*x.d)^2*(μ*x.f)
      +20*x.b*(μ^3*c)*(μ*x.d)*(μ^2*s)- 6*x.b*(μ^3*c)*(μ*x.f)*(μ^2*t)- 42*x.b*(μ*x.d)^5*(μ*x.f)
      - 59*x.b*(μ*x.d)^4*(μ^2*s)+112*x.b*(μ*x.d)^3*(μ*x.f)*(μ^2*t)+102*x.b*(μ*x.d)^2*(μ^2*s)*(μ^2*t)
      - 18*x.b*(μ*x.d)*(μ*x.f)*(μ^2*t)^2- 9*x.b*(μ^2*s)*(μ^2*t)^2- 3*(μ^3*c)*(μ*x.d)^2*(μ*x.e)
      - 2*(μ^3*c)*(μ*x.d)*(μ*x.f)*(μ*x.g)+2*(μ^3*c)*(μ*x.e)*(μ^2*t)- 4/3*(μ^3*c)*(μ*x.f)*(μ^2*r)
      - 4/3*(μ^3*c)*(μ*x.g)*(μ^2*s)- 1/2*(μ*x.d)^5*(μ*x.e)+10/3*(μ*x.d)^4*(μ*x.f)*(μ*x.g)
      - 7*(μ*x.d)^3*(μ*x.e)*(μ^2*t)+14/3*(μ*x.d)^3*(μ*x.f)*(μ^2*r)+14/3*(μ*x.d)^3*(μ*x.g)*(μ^2*s)
      - 6*(μ*x.d)^2*(μ*x.f)*(μ*x.g)*(μ^2*t)+6*(μ*x.d)^2*(μ^2*r)*(μ^2*s)+9/2*(μ*x.d)*(μ*x.e)*(μ^2*t)^2
      - 6*(μ*x.d)*(μ*x.f)*(μ^2*r)*(μ^2*t)- 6*(μ*x.d)*(μ*x.g)*(μ^2*s)*(μ^2*t)
      - 4*(μ^2*r)*(μ^2*s)*(μ^2*t)
def corr10 (x : Upper.Raw K) (μ t c s r : K) := - 203/256*x.y 30^3*x.y 29*(μ^3*c)*(μ*x.d)^2*x.z^3+203/512*x.y 30^3*x.y 29*(μ^3*c)*(μ^2*t)*x.z^3
      - 217/1024*x.y 30^3*x.y 29*(μ*x.d)^5*x.z^3- 287/256*x.y 30^3*x.y 29*(μ*x.d)^3*(μ^2*t)*x.z^3
      +63/1024*x.y 30^3*x.y 29*(μ*x.d)*(μ^2*t)^2*x.z^3- 315/128*x.y 30^3*x.b*(μ^3*c)*(μ*x.d)^2*x.z^3
      +35/64*x.y 30^3*x.b*(μ^3*c)*(μ^2*t)*x.z^3+37/32*x.y 30^3*x.b*(μ*x.d)^5*x.z^3
      - 495/64*x.y 30^3*x.b*(μ*x.d)^3*(μ^2*t)*x.z^3+105/64*x.y 30^3*x.b*(μ*x.d)*(μ^2*t)^2*x.z^3
      +35/192*x.y 30^3*(μ^3*c)*(μ*x.d)*(μ*x.g)*x.z^3+137/768*x.y 30^3*(μ^3*c)*(μ^2*r)*x.z^3
      - 49/512*x.y 30^3*(μ*x.d)^4*(μ*x.g)*x.z^3- 19/192*x.y 30^3*(μ*x.d)^3*(μ^2*r)*x.z^3
      +141/256*x.y 30^3*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z^3+35/64*x.y 30^3*(μ*x.d)*(μ^2*r)*(μ^2*t)*x.z^3
      +1/512*x.y 30^3*(μ*x.g)*(μ^2*t)^2*x.z^3- 1141/128*x.y 30^2*x.y 29*x.a*(μ^3*c)*(μ*x.d)^2*x.z^2
      +133/64*x.y 30^2*x.y 29*x.a*(μ^3*c)*(μ^2*t)*x.z^2+1/12*x.y 30^2*x.y 29*x.a*(μ*x.d)^5*x.z^2
      - 1493/64*x.y 30^2*x.y 29*x.a*(μ*x.d)^3*(μ^2*t)*x.z^2
      +413/64*x.y 30^2*x.y 29*x.a*(μ*x.d)*(μ^2*t)^2*x.z^2
      +119/192*x.y 30^2*x.y 29*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z^2
      +535/768*x.y 30^2*x.y 29*(μ^3*c)*(μ^2*s)*x.z^2- 175/4608*x.y 30^2*x.y 29*(μ*x.d)^4*(μ*x.f)*x.z^2
      +5/192*x.y 30^2*x.y 29*(μ*x.d)^3*(μ^2*s)*x.z^2
      +1201/768*x.y 30^2*x.y 29*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z^2
      +105/64*x.y 30^2*x.y 29*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z^2
      - 59/1536*x.y 30^2*x.y 29*(μ*x.f)*(μ^2*t)^2*x.z^2+27/32*x.y 30^2*x.y 27*(μ^3*c)*(μ*x.d)^2*x.z^3
      - 27/64*x.y 30^2*x.y 27*(μ^3*c)*(μ^2*t)*x.z^3+29/128*x.y 30^2*x.y 27*(μ*x.d)^5*x.z^3
      +37/32*x.y 30^2*x.y 27*(μ*x.d)^3*(μ^2*t)*x.z^3- 3/128*x.y 30^2*x.y 27*(μ*x.d)*(μ^2*t)^2*x.z^3
      - 1575/8*x.y 30^2*x.a*x.b*(μ^3*c)*(μ*x.d)^2*x.z^2+225/8*x.y 30^2*x.a*x.b*(μ^3*c)*(μ^2*t)*x.z^2
      +5727/16*x.y 30^2*x.a*x.b*(μ*x.d)^5*x.z^2- 867*x.y 30^2*x.a*x.b*(μ*x.d)^3*(μ^2*t)*x.z^2
      +2439/16*x.y 30^2*x.a*x.b*(μ*x.d)*(μ^2*t)^2*x.z^2
      +237/32*x.y 30^2*x.a*(μ^3*c)*(μ*x.d)*(μ*x.g)*x.z^2+21/8*x.y 30^2*x.a*(μ^3*c)*(μ^2*r)*x.z^2
      - 789/32*x.y 30^2*x.a*(μ*x.d)^4*(μ*x.g)*x.z^2- 831/32*x.y 30^2*x.a*(μ*x.d)^3*(μ^2*r)*x.z^2
      +1143/32*x.y 30^2*x.a*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z^2
      +711/32*x.y 30^2*x.a*(μ*x.d)*(μ^2*r)*(μ^2*t)*x.z^2- 27/16*x.y 30^2*x.a*(μ*x.g)*(μ^2*t)^2*x.z^2
      +237/32*x.y 30^2*x.b*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z^2+21/8*x.y 30^2*x.b*(μ^3*c)*(μ^2*s)*x.z^2
      - 789/32*x.y 30^2*x.b*(μ*x.d)^4*(μ*x.f)*x.z^2- 831/32*x.y 30^2*x.b*(μ*x.d)^3*(μ^2*s)*x.z^2
      +1143/32*x.y 30^2*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z^2
      +711/32*x.y 30^2*x.b*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z^2- 27/16*x.y 30^2*x.b*(μ*x.f)*(μ^2*t)^2*x.z^2
      - 21/32*x.y 30^2*(μ^3*c)*(μ*x.d)*(μ*x.e)*x.z^2- 3/16*x.y 30^2*(μ^3*c)*(μ*x.f)*(μ*x.g)*x.z^2
      - 9/64*x.y 30^2*(μ*x.d)^4*(μ*x.e)*x.z^2+13/8*x.y 30^2*(μ*x.d)^3*(μ*x.f)*(μ*x.g)*x.z^2
      - 153/64*x.y 30^2*(μ*x.d)^2*(μ*x.e)*(μ^2*t)*x.z^2+51/32*x.y 30^2*(μ*x.d)^2*(μ*x.f)*(μ^2*r)*x.z^2
      +51/32*x.y 30^2*(μ*x.d)^2*(μ*x.g)*(μ^2*s)*x.z^2
      - 9/8*x.y 30^2*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*t)*x.z^2
      +21/16*x.y 30^2*(μ*x.d)*(μ^2*r)*(μ^2*s)*x.z^2+27/64*x.y 30^2*(μ*x.e)*(μ^2*t)^2*x.z^2
      - 9/16*x.y 30^2*(μ*x.f)*(μ^2*r)*(μ^2*t)*x.z^2- 9/16*x.y 30^2*(μ*x.g)*(μ^2*s)*(μ^2*t)*x.z^2
      +21/16*x.y 30*x.y 29*x.y 28*(μ^3*c)*(μ*x.d)^2*x.z
      - 21/32*x.y 30*x.y 29*x.y 28*(μ^3*c)*(μ^2*t)*x.z+21/64*x.y 30*x.y 29*x.y 28*(μ*x.d)^5*x.z
      +7/6*x.y 30*x.y 29*x.y 28*(μ*x.d)^3*(μ^2*t)*x.z+49/64*x.y 30*x.y 29*x.y 28*(μ*x.d)*(μ^2*t)^2*x.z
      - 175/8*x.y 30*x.y 29*x.a^2*(μ^3*c)*(μ*x.d)^2*x.z+21/8*x.y 30*x.y 29*x.a^2*(μ^3*c)*(μ^2*t)*x.z
      +287/16*x.y 30*x.y 29*x.a^2*(μ*x.d)^5*x.z- 1099/12*x.y 30*x.y 29*x.a^2*(μ*x.d)^3*(μ^2*t)*x.z
      +147/16*x.y 30*x.y 29*x.a^2*(μ*x.d)*(μ^2*t)^2*x.z
      +35/12*x.y 30*x.y 29*x.a*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z
      - 343/72*x.y 30*x.y 29*x.a*(μ*x.d)^4*(μ*x.f)*x.z+77/12*x.y 30*x.y 29*x.a*(μ*x.d)^3*(μ^2*s)*x.z
      +343/24*x.y 30*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z
      +7/2*x.y 30*x.y 29*x.a*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z- 7/8*x.y 30*x.y 29*x.a*(μ*x.f)*(μ^2*t)^2*x.z
      - 7/72*x.y 30*x.y 29*(μ^3*c)*(μ*x.f)^2*x.z+7/27*x.y 30*x.y 29*(μ*x.d)^3*(μ*x.f)^2*x.z
      - 7/24*x.y 30*x.y 29*(μ*x.d)^2*(μ*x.f)*(μ^2*s)*x.z
      - 35/72*x.y 30*x.y 29*(μ*x.d)*(μ*x.f)^2*(μ^2*t)*x.z- 7/8*x.y 30*x.y 29*(μ*x.d)*(μ^2*s)^2*x.z
      - 7/12*x.y 30*x.y 29*(μ*x.f)*(μ^2*s)*(μ^2*t)*x.z+63/8*x.y 30*x.y 28*x.b*(μ^3*c)*(μ*x.d)^2*x.z
      - 7/4*x.y 30*x.y 28*x.b*(μ^3*c)*(μ^2*t)*x.z- 7/2*x.y 30*x.y 28*x.b*(μ*x.d)^5*x.z
      +49/2*x.y 30*x.y 28*x.b*(μ*x.d)^3*(μ^2*t)*x.z- 21/4*x.y 30*x.y 28*x.b*(μ*x.d)*(μ^2*t)^2*x.z
      - 7/12*x.y 30*x.y 28*(μ^3*c)*(μ*x.d)*(μ*x.g)*x.z- 7/12*x.y 30*x.y 28*(μ^3*c)*(μ^2*r)*x.z
      +7/24*x.y 30*x.y 28*(μ*x.d)^4*(μ*x.g)*x.z+7/24*x.y 30*x.y 28*(μ*x.d)^3*(μ^2*r)*x.z
      - 7/4*x.y 30*x.y 28*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z- 7/4*x.y 30*x.y 28*(μ*x.d)*(μ^2*r)*(μ^2*t)*x.z
      +77/8*x.y 30*x.y 27*x.a*(μ^3*c)*(μ*x.d)^2*x.z^2- 9/4*x.y 30*x.y 27*x.a*(μ^3*c)*(μ^2*t)*x.z^2
      +1/12*x.y 30*x.y 27*x.a*(μ*x.d)^5*x.z^2+25*x.y 30*x.y 27*x.a*(μ*x.d)^3*(μ^2*t)*x.z^2
      - 7*x.y 30*x.y 27*x.a*(μ*x.d)*(μ^2*t)^2*x.z^2- 2/3*x.y 30*x.y 27*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z^2
      - 3/4*x.y 30*x.y 27*(μ^3*c)*(μ^2*s)*x.z^2+1/36*x.y 30*x.y 27*(μ*x.d)^4*(μ*x.f)*x.z^2
      - 1/24*x.y 30*x.y 27*(μ*x.d)^3*(μ^2*s)*x.z^2- 5/3*x.y 30*x.y 27*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z^2
      - 7/4*x.y 30*x.y 27*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z^2+1/24*x.y 30*x.y 27*(μ*x.f)*(μ^2*t)^2*x.z^2
      - 3/2*x.y 30*x.y 25*(μ^3*c)*(μ*x.d)^2*x.z+3/4*x.y 30*x.y 25*(μ^3*c)*(μ^2*t)*x.z
      - 3/8*x.y 30*x.y 25*(μ*x.d)^5*x.z- 3*x.y 30*x.y 25*(μ*x.d)^3*(μ^2*t)*x.z
      +9/8*x.y 30*x.y 25*(μ*x.d)*(μ^2*t)^2*x.z+1305/2*x.y 30*x.a^2*x.b*(μ^3*c)*(μ*x.d)^2*x.z
      - 75*x.y 30*x.a^2*x.b*(μ^3*c)*(μ^2*t)*x.z- 1379*x.y 30*x.a^2*x.b*(μ*x.d)^5*x.z
      +2787*x.y 30*x.a^2*x.b*(μ*x.d)^3*(μ^2*t)*x.z- 444*x.y 30*x.a^2*x.b*(μ*x.d)*(μ^2*t)^2*x.z
      - 47/2*x.y 30*x.a^2*(μ^3*c)*(μ*x.d)*(μ*x.g)*x.z- 25/4*x.y 30*x.a^2*(μ^3*c)*(μ^2*r)*x.z
      +759/8*x.y 30*x.a^2*(μ*x.d)^4*(μ*x.g)*x.z+209/2*x.y 30*x.a^2*(μ*x.d)^3*(μ^2*r)*x.z
      - 465/4*x.y 30*x.a^2*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z
      - 141/2*x.y 30*x.a^2*(μ*x.d)*(μ^2*r)*(μ^2*t)*x.z+45/8*x.y 30*x.a^2*(μ*x.g)*(μ^2*t)^2*x.z
      - 77/2*x.y 30*x.a*x.b*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z- 25/2*x.y 30*x.a*x.b*(μ^3*c)*(μ^2*s)*x.z
      +1639/12*x.y 30*x.a*x.b*(μ*x.d)^4*(μ*x.f)*x.z+259/2*x.y 30*x.a*x.b*(μ*x.d)^3*(μ^2*s)*x.z
      - 167*x.y 30*x.a*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z
      - 171/2*x.y 30*x.a*x.b*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z+41/4*x.y 30*x.a*x.b*(μ*x.f)*(μ^2*t)^2*x.z
      +13/4*x.y 30*x.a*(μ^3*c)*(μ*x.d)*(μ*x.e)*x.z+x.y 30*x.a*(μ^3*c)*(μ*x.f)*(μ*x.g)*x.z
      - 41/16*x.y 30*x.a*(μ*x.d)^4*(μ*x.e)*x.z- 101/12*x.y 30*x.a*(μ*x.d)^3*(μ*x.f)*(μ*x.g)*x.z
      +99/8*x.y 30*x.a*(μ*x.d)^2*(μ*x.e)*(μ^2*t)*x.z- 10*x.y 30*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*r)*x.z
      - 33/4*x.y 30*x.a*(μ*x.d)^2*(μ*x.g)*(μ^2*s)*x.z
      +21/4*x.y 30*x.a*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*t)*x.z
      - 13/2*x.y 30*x.a*(μ*x.d)*(μ^2*r)*(μ^2*s)*x.z- 27/16*x.y 30*x.a*(μ*x.e)*(μ^2*t)^2*x.z
      +3*x.y 30*x.a*(μ*x.f)*(μ^2*r)*(μ^2*t)*x.z+9/4*x.y 30*x.a*(μ*x.g)*(μ^2*s)*(μ^2*t)*x.z
      +3/8*x.y 30*x.b*(μ^3*c)*(μ*x.f)^2*x.z- 11/4*x.y 30*x.b*(μ*x.d)^3*(μ*x.f)^2*x.z
      - 6*x.y 30*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*s)*x.z+3/2*x.y 30*x.b*(μ*x.d)*(μ*x.f)^2*(μ^2*t)*x.z
      - 5/4*x.y 30*x.b*(μ*x.d)*(μ^2*s)^2*x.z+3/2*x.y 30*x.b*(μ*x.f)*(μ^2*s)*(μ^2*t)*x.z
      - 1/6*x.y 30*(μ^3*c)*(μ*x.e)*(μ*x.f)*x.z+5/24*x.y 30*(μ*x.d)^3*(μ*x.e)*(μ*x.f)*x.z
      +3/8*x.y 30*(μ*x.d)^2*(μ*x.e)*(μ^2*s)*x.z+1/8*x.y 30*(μ*x.d)^2*(μ*x.f)^2*(μ*x.g)*x.z
      - 1/2*x.y 30*(μ*x.d)*(μ*x.e)*(μ*x.f)*(μ^2*t)*x.z+5/24*x.y 30*(μ*x.d)*(μ*x.f)^2*(μ^2*r)*x.z
      +1/3*x.y 30*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*s)*x.z- 1/4*x.y 30*(μ*x.e)*(μ^2*s)*(μ^2*t)*x.z
      +1/3*x.y 30*(μ*x.f)*(μ^2*r)*(μ^2*s)*x.z+1/12*x.y 30*(μ*x.g)*(μ^2*s)^2*x.z
      +63/8*x.y 29*x.y 28*x.a*(μ^3*c)*(μ*x.d)^2- 7/4*x.y 29*x.y 28*x.a*(μ^3*c)*(μ^2*t)
      - 7/2*x.y 29*x.y 28*x.a*(μ*x.d)^5+49/2*x.y 29*x.y 28*x.a*(μ*x.d)^3*(μ^2*t)
      - 21/4*x.y 29*x.y 28*x.a*(μ*x.d)*(μ^2*t)^2- 7/12*x.y 29*x.y 28*(μ^3*c)*(μ*x.d)*(μ*x.f)
      - 7/12*x.y 29*x.y 28*(μ^3*c)*(μ^2*s)+7/24*x.y 29*x.y 28*(μ*x.d)^4*(μ*x.f)
      +7/24*x.y 29*x.y 28*(μ*x.d)^3*(μ^2*s)- 7/4*x.y 29*x.y 28*(μ*x.d)^2*(μ*x.f)*(μ^2*t)
      - 7/4*x.y 29*x.y 28*(μ*x.d)*(μ^2*s)*(μ^2*t)- 3/2*x.y 29*x.y 26*(μ^3*c)*(μ*x.d)^2*x.z
      +3/4*x.y 29*x.y 26*(μ^3*c)*(μ^2*t)*x.z- 3/8*x.y 29*x.y 26*(μ*x.d)^5*x.z
      - 3*x.y 29*x.y 26*(μ*x.d)^3*(μ^2*t)*x.z+9/8*x.y 29*x.y 26*(μ*x.d)*(μ^2*t)^2*x.z
      +95/2*x.y 29*x.a^3*(μ^3*c)*(μ*x.d)^2- 5*x.y 29*x.a^3*(μ^3*c)*(μ^2*t)- 215*x.y 29*x.a^3*(μ*x.d)^5
      +245*x.y 29*x.a^3*(μ*x.d)^3*(μ^2*t)- 30*x.y 29*x.a^3*(μ*x.d)*(μ^2*t)^2
      - 5*x.y 29*x.a^2*(μ^3*c)*(μ*x.d)*(μ*x.f)- 5/4*x.y 29*x.a^2*(μ^3*c)*(μ^2*s)
      +319/8*x.y 29*x.a^2*(μ*x.d)^4*(μ*x.f)+35*x.y 29*x.a^2*(μ*x.d)^3*(μ^2*s)
      - 111/4*x.y 29*x.a^2*(μ*x.d)^2*(μ*x.f)*(μ^2*t)- 15*x.y 29*x.a^2*(μ*x.d)*(μ^2*s)*(μ^2*t)
      +9/8*x.y 29*x.a^2*(μ*x.f)*(μ^2*t)^2+1/8*x.y 29*x.a*(μ^3*c)*(μ*x.f)^2
      - 7/3*x.y 29*x.a*(μ*x.d)^3*(μ*x.f)^2- 17/4*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*s)
      +3/4*x.y 29*x.a*(μ*x.d)*(μ*x.f)^2*(μ^2*t)- 5/4*x.y 29*x.a*(μ*x.d)*(μ^2*s)^2
      +3/4*x.y 29*x.a*(μ*x.f)*(μ^2*s)*(μ^2*t)+1/24*x.y 29*(μ*x.d)^2*(μ*x.f)^3
      +1/8*x.y 29*(μ*x.d)*(μ*x.f)^2*(μ^2*s)+1/12*x.y 29*(μ*x.f)*(μ^2*s)^2
      +5/3*x.y 28*x.y 27*(μ*x.d)^3*(μ^2*t)*x.z- 2*x.y 28*x.y 27*(μ*x.d)*(μ^2*t)^2*x.z
      +630*x.y 28*x.a*x.b*(μ^3*c)*(μ*x.d)^2- 90*x.y 28*x.a*x.b*(μ^3*c)*(μ^2*t)
      - 1133*x.y 28*x.a*x.b*(μ*x.d)^5+2808*x.y 28*x.a*x.b*(μ*x.d)^3*(μ^2*t)
      - 501*x.y 28*x.a*x.b*(μ*x.d)*(μ^2*t)^2- 24*x.y 28*x.a*(μ^3*c)*(μ*x.d)*(μ*x.g)
      - 8*x.y 28*x.a*(μ^3*c)*(μ^2*r)+78*x.y 28*x.a*(μ*x.d)^4*(μ*x.g)+82*x.y 28*x.a*(μ*x.d)^3*(μ^2*r)
      - 118*x.y 28*x.a*(μ*x.d)^2*(μ*x.g)*(μ^2*t)- 72*x.y 28*x.a*(μ*x.d)*(μ^2*r)*(μ^2*t)
      +6*x.y 28*x.a*(μ*x.g)*(μ^2*t)^2- 24*x.y 28*x.b*(μ^3*c)*(μ*x.d)*(μ*x.f)
      - 8*x.y 28*x.b*(μ^3*c)*(μ^2*s)+78*x.y 28*x.b*(μ*x.d)^4*(μ*x.f)+82*x.y 28*x.b*(μ*x.d)^3*(μ^2*s)
      - 118*x.y 28*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)- 72*x.y 28*x.b*(μ*x.d)*(μ^2*s)*(μ^2*t)
      +6*x.y 28*x.b*(μ*x.f)*(μ^2*t)^2+2*x.y 28*(μ^3*c)*(μ*x.d)*(μ*x.e)
      +2/3*x.y 28*(μ^3*c)*(μ*x.f)*(μ*x.g)+1/2*x.y 28*(μ*x.d)^4*(μ*x.e)
      - 46/9*x.y 28*(μ*x.d)^3*(μ*x.f)*(μ*x.g)+15/2*x.y 28*(μ*x.d)^2*(μ*x.e)*(μ^2*t)
      - 5*x.y 28*(μ*x.d)^2*(μ*x.f)*(μ^2*r)- 5*x.y 28*(μ*x.d)^2*(μ*x.g)*(μ^2*s)
      +4*x.y 28*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*t)- 4*x.y 28*(μ*x.d)*(μ^2*r)*(μ^2*s)
      - 3/2*x.y 28*(μ*x.e)*(μ^2*t)^2+2*x.y 28*(μ*x.f)*(μ^2*r)*(μ^2*t)+2*x.y 28*(μ*x.g)*(μ^2*s)*(μ^2*t)
      +25*x.y 27*x.a^2*(μ^3*c)*(μ*x.d)^2*x.z- 3*x.y 27*x.a^2*(μ^3*c)*(μ^2*t)*x.z
      - 41/2*x.y 27*x.a^2*(μ*x.d)^5*x.z+314/3*x.y 27*x.a^2*(μ*x.d)^3*(μ^2*t)*x.z
      - 21/2*x.y 27*x.a^2*(μ*x.d)*(μ^2*t)^2*x.z- 10/3*x.y 27*x.a*(μ^3*c)*(μ*x.d)*(μ*x.f)*x.z
      +49/9*x.y 27*x.a*(μ*x.d)^4*(μ*x.f)*x.z- 22/3*x.y 27*x.a*(μ*x.d)^3*(μ^2*s)*x.z
      - 49/3*x.y 27*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*t)*x.z- 4*x.y 27*x.a*(μ*x.d)*(μ^2*s)*(μ^2*t)*x.z
      +x.y 27*x.a*(μ*x.f)*(μ^2*t)^2*x.z+1/9*x.y 27*(μ^3*c)*(μ*x.f)^2*x.z
      - 8/27*x.y 27*(μ*x.d)^3*(μ*x.f)^2*x.z+1/3*x.y 27*(μ*x.d)^2*(μ*x.f)*(μ^2*s)*x.z
      +5/9*x.y 27*(μ*x.d)*(μ*x.f)^2*(μ^2*t)*x.z+x.y 27*(μ*x.d)*(μ^2*s)^2*x.z
      +2/3*x.y 27*(μ*x.f)*(μ^2*s)*(μ^2*t)*x.z- 9*x.y 26*x.b*(μ^3*c)*(μ*x.d)^2*x.z
      +2*x.y 26*x.b*(μ^3*c)*(μ^2*t)*x.z+4*x.y 26*x.b*(μ*x.d)^5*x.z
      - 28*x.y 26*x.b*(μ*x.d)^3*(μ^2*t)*x.z+6*x.y 26*x.b*(μ*x.d)*(μ^2*t)^2*x.z
      +2/3*x.y 26*(μ^3*c)*(μ*x.d)*(μ*x.g)*x.z+2/3*x.y 26*(μ^3*c)*(μ^2*r)*x.z
      - 1/3*x.y 26*(μ*x.d)^4*(μ*x.g)*x.z- 1/3*x.y 26*(μ*x.d)^3*(μ^2*r)*x.z
      +2*x.y 26*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z+2*x.y 26*(μ*x.d)*(μ^2*r)*(μ^2*t)*x.z
      - 9*x.y 25*x.a*(μ^3*c)*(μ*x.d)^2+2*x.y 25*x.a*(μ^3*c)*(μ^2*t)+4*x.y 25*x.a*(μ*x.d)^5
      - 28*x.y 25*x.a*(μ*x.d)^3*(μ^2*t)+6*x.y 25*x.a*(μ*x.d)*(μ^2*t)^2
      +2/3*x.y 25*(μ^3*c)*(μ*x.d)*(μ*x.f)+2/3*x.y 25*(μ^3*c)*(μ^2*s)- 1/3*x.y 25*(μ*x.d)^4*(μ*x.f)
      - 1/3*x.y 25*(μ*x.d)^3*(μ^2*s)+2*x.y 25*(μ*x.d)^2*(μ*x.f)*(μ^2*t)
      +2*x.y 25*(μ*x.d)*(μ^2*s)*(μ^2*t)+2*x.y 23*(μ^3*c)*(μ*x.d)^2*x.z- x.y 23*(μ^3*c)*(μ^2*t)*x.z
      +1/2*x.y 23*(μ*x.d)^5*x.z+4*x.y 23*(μ*x.d)^3*(μ^2*t)*x.z- 3/2*x.y 23*(μ*x.d)*(μ^2*t)^2*x.z
      +2880*x.a^3*x.b*(μ^3*c)*(μ*x.d)^2- 200*x.a^3*x.b*(μ^3*c)*(μ^2*t)- 11668*x.a^3*x.b*(μ*x.d)^5
      +11424*x.a^3*x.b*(μ*x.d)^3*(μ^2*t)- 708*x.a^3*x.b*(μ*x.d)*(μ^2*t)^2
      - 146/3*x.a^3*(μ^3*c)*(μ*x.d)*(μ*x.g)- 20/3*x.a^3*(μ^3*c)*(μ^2*r)+1420/3*x.a^3*(μ*x.d)^4*(μ*x.g)
      +1702/3*x.a^3*(μ*x.d)^3*(μ^2*r)- 134*x.a^3*(μ*x.d)^2*(μ*x.g)*(μ^2*t)
      - 146*x.a^3*(μ*x.d)*(μ^2*r)*(μ^2*t)- 18*x.a^3*(μ*x.g)*(μ^2*t)^2
      - 342*x.a^2*x.b*(μ^3*c)*(μ*x.d)*(μ*x.f)- 20*x.a^2*x.b*(μ^3*c)*(μ^2*s)
      +5632/3*x.a^2*x.b*(μ*x.d)^4*(μ*x.f)+594*x.a^2*x.b*(μ*x.d)^3*(μ^2*s)
      - 1366*x.a^2*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*t)- 306*x.a^2*x.b*(μ*x.d)*(μ^2*s)*(μ^2*t)
      +66*x.a^2*x.b*(μ*x.f)*(μ^2*t)^2+24*x.a^2*(μ^3*c)*(μ*x.d)*(μ*x.e)+4*x.a^2*(μ^3*c)*(μ*x.f)*(μ*x.g)
      - 65/2*x.a^2*(μ*x.d)^4*(μ*x.e)- 50*x.a^2*(μ*x.d)^3*(μ*x.f)*(μ*x.g)
      +54*x.a^2*(μ*x.d)^2*(μ*x.e)*(μ^2*t)- 78*x.a^2*(μ*x.d)^2*(μ*x.f)*(μ^2*r)
      - 36*x.a^2*(μ*x.d)^2*(μ*x.g)*(μ^2*s)+6*x.a^2*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*t)
      - 48*x.a^2*(μ*x.d)*(μ^2*r)*(μ^2*s)+9/2*x.a^2*(μ*x.e)*(μ^2*t)^2+12*x.a^2*(μ*x.f)*(μ^2*r)*(μ^2*t)
      - 6*x.a^2*(μ*x.g)*(μ^2*s)*(μ^2*t)+28/3*x.a*x.b*(μ^3*c)*(μ*x.f)^2
      - 650/9*x.a*x.b*(μ*x.d)^3*(μ*x.f)^2- 62*x.a*x.b*(μ*x.d)^2*(μ*x.f)*(μ^2*s)
      +74/3*x.a*x.b*(μ*x.d)*(μ*x.f)^2*(μ^2*t)+60*x.a*x.b*(μ*x.d)*(μ^2*s)^2
      +38*x.a*x.b*(μ*x.f)*(μ^2*s)*(μ^2*t)- 2*x.a*(μ^3*c)*(μ*x.e)*(μ*x.f)
      +14/3*x.a*(μ*x.d)^3*(μ*x.e)*(μ*x.f)- 12*x.a*(μ*x.d)^2*(μ*x.e)*(μ^2*s)
      - x.a*(μ*x.d)^2*(μ*x.f)^2*(μ*x.g)- 3*x.a*(μ*x.d)*(μ*x.e)*(μ*x.f)*(μ^2*t)
      +2*x.a*(μ*x.d)*(μ*x.f)^2*(μ^2*r)+2*x.a*(μ*x.d)*(μ*x.f)*(μ*x.g)*(μ^2*s)
      +3*x.a*(μ*x.e)*(μ^2*s)*(μ^2*t)+2/3*x.a*(μ*x.f)^2*(μ*x.g)*(μ^2*t)+4*x.a*(μ*x.f)*(μ^2*r)*(μ^2*s)
      - x.a*(μ*x.g)*(μ^2*s)^2- 1/9*x.b*(μ*x.d)^2*(μ*x.f)^3+4/9*x.b*(μ*x.f)^3*(μ^2*t)
      - x.b*(μ*x.f)*(μ^2*s)^2- 1/6*(μ*x.d)^2*(μ*x.e)*(μ*x.f)^2+(μ*x.d)*(μ*x.e)*(μ*x.f)*(μ^2*s)
      +4/27*(μ*x.d)*(μ*x.f)^3*(μ*x.g)- 1/6*(μ*x.e)*(μ*x.f)^2*(μ^2*t)+3/2*(μ*x.e)*(μ^2*s)^2
      +1/27*(μ*x.f)^3*(μ^2*r)+1/9*(μ*x.f)^2*(μ*x.g)*(μ^2*s)

theorem generic10 [CharZero K] (a : Final.Tail T V P Q) (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 29 (Final.row3 T V W P L O t c s r) (main10 x μ t c s r) (corr10 x μ t c s r) := by
  apply (((((((((piece10x0 l h b).add (piece10x1 h b)).add (piece10x2 a l h b)).add (piece10x3 a l h b)).add (piece10x4 h b)).add (piece10x5 h b)).add (piece10x6 a l h b)).add (piece10x7 h b)).add (piece10x8 h b)).adjust
  · unfold Final.row3
    unfold Final.termO3 Final.termT3 Final.termD3 Final.termC3 Final.termU3 Final.termV3 Final.termS3 Final.termR3 Final.termM3 Final.termN3 Final.termZ3 Final.termB3 Final.termL3 Final.termG3
    ring
  · unfold main10
    ring
  unfold corr10
  ring

#print axioms generic10

theorem physical10 [CharZero K] (d : Lower Y T V W P L O t c s r) (a : Final.Tail T V P Q) (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 29 0 (main10 x μ t c s r) (corr10 x μ t c s r) := by
  have p := generic10 a l h b
  rwa [d.tenth] at p

#print axioms main10
#print axioms corr10
#print axioms physical10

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
def keep10 (x : Upper.Raw K) (μ t c s r : K) :=
  63/8*x.y 30*x.y 28*x.b*(μ^3*c)*(μ*x.d)^2*x.z- 7/4*x.y 30*x.y 28*x.b*(μ^3*c)*(μ^2*t)*x.z
      - 7/2*x.y 30*x.y 28*x.b*(μ*x.d)^5*x.z+49/2*x.y 30*x.y 28*x.b*(μ*x.d)^3*(μ^2*t)*x.z
      - 21/4*x.y 30*x.y 28*x.b*(μ*x.d)*(μ^2*t)^2*x.z- 7/12*x.y 30*x.y 28*(μ^3*c)*(μ*x.d)*(μ*x.g)*x.z
      - 7/12*x.y 30*x.y 28*(μ^3*c)*(μ^2*r)*x.z+7/24*x.y 30*x.y 28*(μ*x.d)^4*(μ*x.g)*x.z
      +7/24*x.y 30*x.y 28*(μ*x.d)^3*(μ^2*r)*x.z- 7/4*x.y 30*x.y 28*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z
      - 7/4*x.y 30*x.y 28*(μ*x.d)*(μ^2*r)*(μ^2*t)*x.z+63/8*x.y 29*x.y 28*x.a*(μ^3*c)*(μ*x.d)^2
      - 7/4*x.y 29*x.y 28*x.a*(μ^3*c)*(μ^2*t)- 7/2*x.y 29*x.y 28*x.a*(μ*x.d)^5
      +49/2*x.y 29*x.y 28*x.a*(μ*x.d)^3*(μ^2*t)- 21/4*x.y 29*x.y 28*x.a*(μ*x.d)*(μ^2*t)^2
      - 7/12*x.y 29*x.y 28*(μ^3*c)*(μ*x.d)*(μ*x.f)- 7/12*x.y 29*x.y 28*(μ^3*c)*(μ^2*s)
      +7/24*x.y 29*x.y 28*(μ*x.d)^4*(μ*x.f)+7/24*x.y 29*x.y 28*(μ*x.d)^3*(μ^2*s)
      - 7/4*x.y 29*x.y 28*(μ*x.d)^2*(μ*x.f)*(μ^2*t)- 7/4*x.y 29*x.y 28*(μ*x.d)*(μ^2*s)*(μ^2*t)
      +95/2*x.y 29*x.a^3*(μ^3*c)*(μ*x.d)^2- 5*x.y 29*x.a^3*(μ^3*c)*(μ^2*t)- 215*x.y 29*x.a^3*(μ*x.d)^5
      +245*x.y 29*x.a^3*(μ*x.d)^3*(μ^2*t)- 30*x.y 29*x.a^3*(μ*x.d)*(μ^2*t)^2
      - 5*x.y 29*x.a^2*(μ^3*c)*(μ*x.d)*(μ*x.f)- 5/4*x.y 29*x.a^2*(μ^3*c)*(μ^2*s)
      +319/8*x.y 29*x.a^2*(μ*x.d)^4*(μ*x.f)+35*x.y 29*x.a^2*(μ*x.d)^3*(μ^2*s)
      - 111/4*x.y 29*x.a^2*(μ*x.d)^2*(μ*x.f)*(μ^2*t)- 15*x.y 29*x.a^2*(μ*x.d)*(μ^2*s)*(μ^2*t)
      +9/8*x.y 29*x.a^2*(μ*x.f)*(μ^2*t)^2+1/8*x.y 29*x.a*(μ^3*c)*(μ*x.f)^2
      - 7/3*x.y 29*x.a*(μ*x.d)^3*(μ*x.f)^2- 17/4*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*s)
      +3/4*x.y 29*x.a*(μ*x.d)*(μ*x.f)^2*(μ^2*t)- 5/4*x.y 29*x.a*(μ*x.d)*(μ^2*s)^2
      +3/4*x.y 29*x.a*(μ*x.f)*(μ^2*s)*(μ^2*t)+1/24*x.y 29*(μ*x.d)^2*(μ*x.f)^3
      +1/8*x.y 29*(μ*x.d)*(μ*x.f)^2*(μ^2*s)+1/12*x.y 29*(μ*x.f)*(μ^2*s)^2
      - 9*x.y 26*x.b*(μ^3*c)*(μ*x.d)^2*x.z+2*x.y 26*x.b*(μ^3*c)*(μ^2*t)*x.z+4*x.y 26*x.b*(μ*x.d)^5*x.z
      - 28*x.y 26*x.b*(μ*x.d)^3*(μ^2*t)*x.z+6*x.y 26*x.b*(μ*x.d)*(μ^2*t)^2*x.z
      +2/3*x.y 26*(μ^3*c)*(μ*x.d)*(μ*x.g)*x.z+2/3*x.y 26*(μ^3*c)*(μ^2*r)*x.z
      - 1/3*x.y 26*(μ*x.d)^4*(μ*x.g)*x.z- 1/3*x.y 26*(μ*x.d)^3*(μ^2*r)*x.z
      +2*x.y 26*(μ*x.d)^2*(μ*x.g)*(μ^2*t)*x.z+2*x.y 26*(μ*x.d)*(μ^2*r)*(μ^2*t)*x.z
      - 9*x.y 25*x.a*(μ^3*c)*(μ*x.d)^2+2*x.y 25*x.a*(μ^3*c)*(μ^2*t)+4*x.y 25*x.a*(μ*x.d)^5
      - 28*x.y 25*x.a*(μ*x.d)^3*(μ^2*t)+6*x.y 25*x.a*(μ*x.d)*(μ^2*t)^2
      +2/3*x.y 25*(μ^3*c)*(μ*x.d)*(μ*x.f)+2/3*x.y 25*(μ^3*c)*(μ^2*s)- 1/3*x.y 25*(μ*x.d)^4*(μ*x.f)
      - 1/3*x.y 25*(μ*x.d)^3*(μ^2*s)+2*x.y 25*(μ*x.d)^2*(μ*x.f)*(μ^2*t)
      +2*x.y 25*(μ*x.d)*(μ^2*s)*(μ^2*t)

theorem filter10 [CharZero K] (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (corr10 x μ t c s r-keep10 x μ t c s r) := by
  rw [show corr10 x μ t c s r-keep10 x μ t c s r=
      err10g0 x μ t c s r+err10g1 x μ t c s r+err10g2 x μ t c s r+err10g3 x μ t c s r+err10g4 x μ t c s r+err10g5 x μ t c s r+err10g6 x μ t c s r+err10g7 x μ t c s r+err10g8 x μ t c s r+err10g9 x μ t c s r+err10g10 x μ t c s r+err10g11 x μ t c s r by
        unfold corr10 keep10 err10g0 err10g1 err10g2 err10g3 err10g4 err10g5 err10g6 err10g7 err10g8 err10g9 err10g10 err10g11
        ring]
  exact (((((((((((small10g0 h).add (small10g1 h)).add (small10g2 h)).add (small10g3 h)).add (small10g4 h)).add (small10g5 h)).add (small10g6 h)).add (small10g7 h)).add (small10g8 h)).add (small10g9 h)).add (small10g10 h)).add (small10g11 h)

#print axioms keep10
#print axioms filter10

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}

theorem clear9 [CharZero K] (x : Upper.Raw K) (μ t c s r A B : K)
    (ha : A≠0) (hb : B≠0) :
    value9 (sample x μ t c s r A B)=
      9*((main9 x μ t c s r+μ*keep9 x μ t c s r)/B) := by
  simp only [value9,sample,main9,keep9]
  field_simp
  ring

theorem limit9 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (hi : v A≤I)
    (d : Lower Y T V W P L O t c s r) (a : Final.Tail T V P Q)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) : v (value9 (sample x μ t c s r A B))<1 := by
  have p := physical9 d a l h b
  have e := k.second p ab rfl hi (filter9 k)
  have hp : 0<v B := pos_of_ne_zero ((_root_.map_ne_zero v).mpr hb)
  have scalar : v 9=1 := by simpa only [Nat.cast_ofNat] using k.num 9 (by decide)
  rw [clear9 x μ t c s r A B ha hb,map_mul,map_div₀,scalar,one_mul,div_lt_one₀ hp]
  exact e

#print axioms clear9
#print axioms limit9

theorem clear10 [CharZero K] (x : Upper.Raw K) (μ t c s r A B : K)
    (ha : A≠0) (hb : B≠0) :
    value10 (sample x μ t c s r A B)=
      6*((main10 x μ t c s r+μ*keep10 x μ t c s r)/(A*B)) := by
  simp only [value10,sample,main10,keep10]
  field_simp
  ring

theorem limit10 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B)
    (d : Lower Y T V W P L O t c s r) (a : Final.Tail T V P Q)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) : v (value10 (sample x μ t c s r A B))<1 := by
  have p := physical10 d a l h b
  have e := Radius.both p ab rfl (filter10 k)
  have hp : 0<v (A*B) := pos_of_ne_zero ((_root_.map_ne_zero v).mpr (mul_ne_zero ha hb))
  have scalar : v 6=1 := by simpa only [Nat.cast_ofNat] using k.num 6 (by decide)
  rw [clear10 x μ t c s r A B ha hb,map_mul,map_div₀,scalar,one_mul,div_lt_one₀ hp,map_mul]
  exact e

#print axioms clear10
#print axioms limit10

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
