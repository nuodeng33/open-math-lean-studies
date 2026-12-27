import SecondPoleLinkPeakExtraOcticNarrow

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}

def main4 (x : Upper.Raw K) (μ t c s r : K) := 7/12*x.y 30*x.y 29*(μ*x.d)^4*x.z- 7/8*x.y 30*x.y 29*(μ*x.d)^2*(μ^2*t)*x.z- 2/3*x.y 27*(μ*x.d)^4*x.z
      +x.y 27*(μ*x.d)^2*(μ^2*t)*x.z- 240*x.a*x.b*(μ*x.d)^4+120*x.a*x.b*(μ*x.d)^2*(μ^2*t)
      +40/3*x.a*(μ*x.d)^3*(μ*x.g)+40/3*x.b*(μ*x.d)^3*(μ*x.f)- (μ^3*c)*(μ*x.e)- 2*(μ*x.d)^3*(μ*x.e)
      - 2/3*(μ*x.d)^2*(μ*x.f)*(μ*x.g)- 2/3*(μ*x.f)*(μ*x.g)*(μ^2*t)+2*(μ^2*r)*(μ^2*s)
def corr4 (x : Upper.Raw K) (μ t _c s _r : K) := - 105/256*x.y 30^3*x.y 29*(μ*x.d)^3*x.z^3+203/512*x.y 30^3*x.y 29*(μ*x.d)*(μ^2*t)*x.z^3
      - 245/192*x.y 30^3*x.b*(μ*x.d)^3*x.z^3+35/64*x.y 30^3*x.b*(μ*x.d)*(μ^2*t)*x.z^3
      +35/384*x.y 30^3*(μ*x.d)^2*(μ*x.g)*x.z^3- 889/192*x.y 30^2*x.y 29*x.a*(μ*x.d)^3*x.z^2
      +133/64*x.y 30^2*x.y 29*x.a*(μ*x.d)*(μ^2*t)*x.z^2
      +119/384*x.y 30^2*x.y 29*(μ*x.d)^2*(μ*x.f)*x.z^2+7/16*x.y 30^2*x.y 27*(μ*x.d)^3*x.z^3
      - 27/64*x.y 30^2*x.y 27*(μ*x.d)*(μ^2*t)*x.z^3- 405/4*x.y 30^2*x.a*x.b*(μ*x.d)^3*x.z^2
      +225/8*x.y 30^2*x.a*x.b*(μ*x.d)*(μ^2*t)*x.z^2+75/16*x.y 30^2*x.a*(μ*x.d)^2*(μ*x.g)*x.z^2
      +75/16*x.y 30^2*x.b*(μ*x.d)^2*(μ*x.f)*x.z^2- 27/64*x.y 30^2*(μ*x.d)^2*(μ*x.e)*x.z^2
      - 7/32*x.y 30^2*(μ*x.d)*(μ*x.f)*(μ*x.g)*x.z^2+21/32*x.y 30*x.y 29*x.y 28*(μ*x.d)^3*x.z
      - 21/32*x.y 30*x.y 29*x.y 28*(μ*x.d)*(μ^2*t)*x.z- 91/6*x.y 30*x.y 29*x.a^2*(μ*x.d)^3*x.z
      +21/8*x.y 30*x.y 29*x.a^2*(μ*x.d)*(μ^2*t)*x.z+7/3*x.y 30*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)*x.z
      - 7/72*x.y 30*x.y 29*(μ*x.d)*(μ*x.f)^2*x.z+49/12*x.y 30*x.y 28*x.b*(μ*x.d)^3*x.z
      - 7/4*x.y 30*x.y 28*x.b*(μ*x.d)*(μ^2*t)*x.z- 7/24*x.y 30*x.y 28*(μ*x.d)^2*(μ*x.g)*x.z
      +5*x.y 30*x.y 27*x.a*(μ*x.d)^3*x.z^2- 9/4*x.y 30*x.y 27*x.a*(μ*x.d)*(μ^2*t)*x.z^2
      - 1/3*x.y 30*x.y 27*(μ*x.d)^2*(μ*x.f)*x.z^2- 3/4*x.y 30*x.y 25*(μ*x.d)^3*x.z
      +3/4*x.y 30*x.y 25*(μ*x.d)*(μ^2*t)*x.z+345*x.y 30*x.a^2*x.b*(μ*x.d)^3*x.z
      - 75*x.y 30*x.a^2*x.b*(μ*x.d)*(μ^2*t)*x.z- 25/2*x.y 30*x.a^2*(μ*x.d)^2*(μ*x.g)*x.z
      - 20*x.y 30*x.a*x.b*(μ*x.d)^2*(μ*x.f)*x.z+9/4*x.y 30*x.a*(μ*x.d)^2*(μ*x.e)*x.z
      +1/6*x.y 30*x.a*(μ*x.d)*(μ*x.f)*(μ*x.g)*x.z- 1/8*x.y 30*(μ*x.d)*(μ*x.e)*(μ*x.f)*x.z
      +1/8*x.y 30*(μ*x.e)*(μ^2*s)*x.z+1/24*x.y 30*(μ*x.f)^2*(μ*x.g)*x.z
      +49/12*x.y 29*x.y 28*x.a*(μ*x.d)^3- 7/4*x.y 29*x.y 28*x.a*(μ*x.d)*(μ^2*t)
      - 7/24*x.y 29*x.y 28*(μ*x.d)^2*(μ*x.f)- 3/4*x.y 29*x.y 26*(μ*x.d)^3*x.z
      +3/4*x.y 29*x.y 26*(μ*x.d)*(μ^2*t)*x.z+25*x.y 29*x.a^3*(μ*x.d)^3- 5*x.y 29*x.a^3*(μ*x.d)*(μ^2*t)
      - 5/2*x.y 29*x.a^2*(μ*x.d)^2*(μ*x.f)+1/216*x.y 29*(μ*x.f)^3+330*x.y 28*x.a*x.b*(μ*x.d)^3
      - 90*x.y 28*x.a*x.b*(μ*x.d)*(μ^2*t)- 15*x.y 28*x.a*(μ*x.d)^2*(μ*x.g)
      - 15*x.y 28*x.b*(μ*x.d)^2*(μ*x.f)+3/2*x.y 28*(μ*x.d)^2*(μ*x.e)
      +2/3*x.y 28*(μ*x.d)*(μ*x.f)*(μ*x.g)+52/3*x.y 27*x.a^2*(μ*x.d)^3*x.z
      - 3*x.y 27*x.a^2*(μ*x.d)*(μ^2*t)*x.z- 8/3*x.y 27*x.a*(μ*x.d)^2*(μ*x.f)*x.z
      +1/9*x.y 27*(μ*x.d)*(μ*x.f)^2*x.z- 14/3*x.y 26*x.b*(μ*x.d)^3*x.z
      +2*x.y 26*x.b*(μ*x.d)*(μ^2*t)*x.z+1/3*x.y 26*(μ*x.d)^2*(μ*x.g)*x.z- 14/3*x.y 25*x.a*(μ*x.d)^3
      +2*x.y 25*x.a*(μ*x.d)*(μ^2*t)+1/3*x.y 25*(μ*x.d)^2*(μ*x.f)+x.y 23*(μ*x.d)^3*x.z
      - x.y 23*(μ*x.d)*(μ^2*t)*x.z+6080/3*x.a^3*x.b*(μ*x.d)^3- 200*x.a^3*x.b*(μ*x.d)*(μ^2*t)
      - 100/3*x.a^3*(μ*x.d)^2*(μ*x.g)- 300*x.a^2*x.b*(μ*x.d)^2*(μ*x.f)+9*x.a^2*(μ*x.d)^2*(μ*x.e)
      +2*x.a^2*(μ*x.d)*(μ*x.f)*(μ*x.g)+40/3*x.a*x.b*(μ*x.d)*(μ*x.f)^2- 3*x.a*(μ*x.d)*(μ*x.e)*(μ*x.f)
      +3*x.a*(μ*x.e)*(μ^2*s)+1/9*x.a*(μ*x.f)^2*(μ*x.g)- 5/27*x.b*(μ*x.f)^3+1/6*(μ*x.e)*(μ*x.f)^2

theorem generic4 [CharZero K] (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 21 (raw4 V W P O t c s r) (main4 x μ t c s r) (corr4 x μ t c s r) := by
  have k0 : v 2=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 2 (by decide)
  have a1 := (lowero21 l h).add (((h.p9).mul (h.v4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a2 := (a1).add (((h.p9).cross (h.w2) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide))
  have a3 := (a2).add (((b.r11).mul (b.s10) h.scale (by decide) (by decide)).times k0)
  have a4 := (a3).sub ((h.p13).mul (b.t8) h.scale (by decide) (by decide))
  have a5 := (a4).sub ((h.p9).mul (b.c12) h.scale (by decide) (by decide))
  apply (a5).adjust
  · unfold raw4
    ring
  · unfold main4
    ring
  unfold corr4
  ring

#print axioms generic4

theorem physical4 [CharZero K] (d : Lower Y T V W P L O t c s r) (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 21 0 (main4 x μ t c s r) (corr4 x μ t c s r) := by
  have p := generic4 l h b
  rwa [d.fourth] at p

#print axioms main4
#print axioms corr4
#print axioms physical4

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}

def main5 (x : Upper.Raw K) (μ t c s _r : K) := - 32*x.a*(μ*x.d)^5+40*x.a*(μ*x.d)^3*(μ^2*t)+2*(μ^3*c)*(μ^2*s)+7/3*(μ*x.d)^4*(μ*x.f)
      +4*(μ*x.d)^3*(μ^2*s)- 2*(μ*x.d)^2*(μ*x.f)*(μ^2*t)- (μ*x.f)*(μ^2*t)^2
def corr5 (x : Upper.Raw K) (μ t _c s _r : K) := - 35/192*x.y 30^3*(μ*x.d)^4*x.z^3+35/128*x.y 30^3*(μ*x.d)^2*(μ^2*t)*x.z^3
      - 15*x.y 30^2*x.a*(μ*x.d)^4*x.z^2+225/16*x.y 30^2*x.a*(μ*x.d)^2*(μ^2*t)*x.z^2
      +29/32*x.y 30^2*(μ*x.d)^3*(μ*x.f)*x.z^2+27/32*x.y 30^2*(μ*x.d)^2*(μ^2*s)*x.z^2
      - 21/32*x.y 30^2*(μ*x.d)*(μ*x.f)*(μ^2*t)*x.z^2+7/12*x.y 30*x.y 28*(μ*x.d)^4*x.z
      - 7/8*x.y 30*x.y 28*(μ*x.d)^2*(μ^2*t)*x.z+65*x.y 30*x.a^2*(μ*x.d)^4*x.z
      - 75/2*x.y 30*x.a^2*(μ*x.d)^2*(μ^2*t)*x.z- 37/6*x.y 30*x.a*(μ*x.d)^3*(μ*x.f)*x.z
      - 9/2*x.y 30*x.a*(μ*x.d)^2*(μ^2*s)*x.z+1/2*x.y 30*x.a*(μ*x.d)*(μ*x.f)*(μ^2*t)*x.z
      +1/8*x.y 30*(μ*x.d)^2*(μ*x.f)^2*x.z+1/4*x.y 30*(μ*x.d)*(μ*x.f)*(μ^2*s)*x.z
      +1/8*x.y 30*(μ*x.f)^2*(μ^2*t)*x.z- 1/8*x.y 30*(μ^2*s)^2*x.z+50*x.y 28*x.a*(μ*x.d)^4
      - 45*x.y 28*x.a*(μ*x.d)^2*(μ^2*t)- 3*x.y 28*(μ*x.d)^3*(μ*x.f)- 3*x.y 28*(μ*x.d)^2*(μ^2*s)
      +2*x.y 28*(μ*x.d)*(μ*x.f)*(μ^2*t)- 2/3*x.y 26*(μ*x.d)^4*x.z+x.y 26*(μ*x.d)^2*(μ^2*t)*x.z
      +1280/3*x.a^3*(μ*x.d)^4- 100*x.a^3*(μ*x.d)^2*(μ^2*t)- 94*x.a^2*(μ*x.d)^3*(μ*x.f)
      - 18*x.a^2*(μ*x.d)^2*(μ^2*s)+6*x.a^2*(μ*x.d)*(μ*x.f)*(μ^2*t)+7*x.a*(μ*x.d)^2*(μ*x.f)^2
      +6*x.a*(μ*x.d)*(μ*x.f)*(μ^2*s)+1/3*x.a*(μ*x.f)^2*(μ^2*t)- 3*x.a*(μ^2*s)^2
      - 5/27*(μ*x.d)*(μ*x.f)^3- 1/3*(μ*x.f)^2*(μ^2*s)

theorem generic5 [CharZero K] (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 22 (raw5 V W P L O t c s) (main5 x μ t c s r) (corr5 x μ t c s r) := by
  have k0 : v 2=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 2 (by decide)
  have a1 := (lowero22 l h).add (((h.p12).mul (h.v2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a2 := (a1).add (((b.c12).mul (b.s10) h.scale (by decide) (by decide)).times k0)
  have a3 := (a2).sub (((h.l6).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a4 := (a3).sub ((h.p12).mul (b.s10) h.scale (by decide) (by decide))
  have a5 := (a4).sub ((h.p14).mul (b.t8) h.scale (by decide) (by decide))
  have a6 := (a5).sub (((h.w2).cross (b.s10) h.scale (by decide) (by decide)).mul (b.s10) h.scale (by decide) (by decide))
  apply (a6).adjust
  · unfold raw5 Upper.c0
    ring
  · unfold main5
    ring
  unfold corr5
  ring

#print axioms generic5

theorem physical5 [CharZero K] (d : Lower Y T V W P L O t c s r) (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 22 0 (main5 x μ t c s r) (corr5 x μ t c s r) := by
  have p := generic5 l h b
  rwa [d.fifth] at p

#print axioms main5
#print axioms corr5
#print axioms physical5

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}

def main6 (x : Upper.Raw K) (μ t c _s r : K) := - 32*x.b*(μ*x.d)^5+40*x.b*(μ*x.d)^3*(μ^2*t)+2*(μ^3*c)*(μ^2*r)+7/3*(μ*x.d)^4*(μ*x.g)
      +4*(μ*x.d)^3*(μ^2*r)- 2*(μ*x.d)^2*(μ*x.g)*(μ^2*t)- (μ*x.g)*(μ^2*t)^2
def corr6 (x : Upper.Raw K) (μ t c s r : K) := - 21/64*x.y 30^2*x.y 29*(μ*x.d)^4*x.z^2+63/128*x.y 30^2*x.y 29*(μ*x.d)^2*(μ^2*t)*x.z^2
      - 15*x.y 30^2*x.b*(μ*x.d)^4*x.z^2+225/16*x.y 30^2*x.b*(μ*x.d)^2*(μ^2*t)*x.z^2
      +29/32*x.y 30^2*(μ*x.d)^3*(μ*x.g)*x.z^2+27/32*x.y 30^2*(μ*x.d)^2*(μ^2*r)*x.z^2
      - 21/32*x.y 30^2*(μ*x.d)*(μ*x.g)*(μ^2*t)*x.z^2+7/2*x.y 30*x.y 29*x.a*(μ*x.d)^4*x.z
      +7/2*x.y 30*x.y 29*x.a*(μ*x.d)^2*(μ^2*t)*x.z- 7/72*x.y 30*x.y 29*(μ*x.d)^3*(μ*x.f)*x.z
      - 7/8*x.y 30*x.y 29*(μ*x.d)^2*(μ^2*s)*x.z- 7/12*x.y 30*x.y 29*(μ*x.d)*(μ*x.f)*(μ^2*t)*x.z
      +1/3*x.y 30*x.y 27*(μ*x.d)^4*x.z^2- 1/2*x.y 30*x.y 27*(μ*x.d)^2*(μ^2*t)*x.z^2
      - 10*x.y 30*x.a*x.b*(μ*x.d)^4*x.z+1/2*x.y 30*x.a*(μ*x.d)^3*(μ*x.g)*x.z
      - 9/2*x.y 30*x.a*(μ*x.d)^2*(μ^2*r)*x.z+1/2*x.y 30*x.a*(μ*x.d)*(μ*x.g)*(μ^2*t)*x.z
      +5/3*x.y 30*x.b*(μ*x.d)^3*(μ*x.f)*x.z- 1/4*x.y 30*(μ^3*c)*(μ*x.e)*x.z
      - 1/2*x.y 30*(μ*x.d)^3*(μ*x.e)*x.z- 1/12*x.y 30*(μ*x.d)^2*(μ*x.f)*(μ*x.g)*x.z
      +1/4*x.y 30*(μ*x.d)*(μ*x.f)*(μ^2*r)*x.z- 1/12*x.y 30*(μ*x.f)*(μ*x.g)*(μ^2*t)*x.z
      +1/2*x.y 30*(μ^2*r)*(μ^2*s)*x.z+7/12*x.y 29*x.y 28*(μ*x.d)^4
      - 7/8*x.y 29*x.y 28*(μ*x.d)^2*(μ^2*t)+15*x.y 29*x.a^2*(μ*x.d)^4
      - 15/2*x.y 29*x.a^2*(μ*x.d)^2*(μ^2*t)- 5/3*x.y 29*x.a*(μ*x.d)^3*(μ*x.f)
      +1/24*x.y 29*(μ*x.d)^2*(μ*x.f)^2+1/24*x.y 29*(μ*x.f)^2*(μ^2*t)- 1/8*x.y 29*(μ^2*s)^2
      +50*x.y 28*x.b*(μ*x.d)^4- 45*x.y 28*x.b*(μ*x.d)^2*(μ^2*t)- 3*x.y 28*(μ*x.d)^3*(μ*x.g)
      - 3*x.y 28*(μ*x.d)^2*(μ^2*r)+2*x.y 28*(μ*x.d)*(μ*x.g)*(μ^2*t)- 4*x.y 27*x.a*(μ*x.d)^4*x.z
      - 4*x.y 27*x.a*(μ*x.d)^2*(μ^2*t)*x.z+1/9*x.y 27*(μ*x.d)^3*(μ*x.f)*x.z
      +x.y 27*(μ*x.d)^2*(μ^2*s)*x.z+2/3*x.y 27*(μ*x.d)*(μ*x.f)*(μ^2*t)*x.z- 2/3*x.y 25*(μ*x.d)^4
      +x.y 25*(μ*x.d)^2*(μ^2*t)+160*x.a^2*x.b*(μ*x.d)^4- 420*x.a^2*x.b*(μ*x.d)^2*(μ^2*t)
      - 122/3*x.a^2*(μ*x.d)^3*(μ*x.g)- 18*x.a^2*(μ*x.d)^2*(μ^2*r)+6*x.a^2*(μ*x.d)*(μ*x.g)*(μ^2*t)
      - 280/3*x.a*x.b*(μ*x.d)^3*(μ*x.f)+120*x.a*x.b*(μ*x.d)^2*(μ^2*s)
      +80*x.a*x.b*(μ*x.d)*(μ*x.f)*(μ^2*t)+2*x.a*(μ^3*c)*(μ*x.e)- 16*x.a*(μ*x.d)^3*(μ*x.e)
      +34/3*x.a*(μ*x.d)^2*(μ*x.f)*(μ*x.g)+6*x.a*(μ*x.d)*(μ*x.f)*(μ^2*r)- 2*x.a*(μ*x.f)*(μ*x.g)*(μ^2*t)
      - 4*x.a*(μ^2*r)*(μ^2*s)+5*x.b*(μ*x.d)^2*(μ*x.f)^2- 5/3*x.b*(μ*x.f)^2*(μ^2*t)- 3*x.b*(μ^2*s)^2
      +(μ*x.d)^2*(μ*x.e)*(μ*x.f)+3*(μ*x.d)*(μ*x.e)*(μ^2*s)- 5/9*(μ*x.d)*(μ*x.f)^2*(μ*x.g)
      +(μ*x.e)*(μ*x.f)*(μ^2*t)- 1/3*(μ*x.f)^2*(μ^2*r)- 2/3*(μ*x.f)*(μ*x.g)*(μ^2*s)

theorem generic6 [CharZero K] (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 23 (raw6 T V W P L O t c s r) (main6 x μ t c s r) (corr6 x μ t c s r) := by
  have k0 : v 2=1 := by simpa only [Nat.cast_ofNat] using h.scale.num 2 (by decide)
  have a1 := (lowero23 l h).add (((h.p12).mul (h.v3) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a2 := (a1).add (((h.p9).mul (h.t4) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide))
  have a3 := (a2).add (((h.p9).cross (h.t6) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a4 := (a3).add ((((h.v2).mul (b.r11) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide)).times k0)
  have a5 := (a4).add (((b.c12).mul (b.r11) h.scale (by decide) (by decide)).times k0)
  have a6 := (a5).sub (((h.l7).mul (b.t8) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a7 := (a6).sub ((h.p12).mul (b.r11) h.scale (by decide) (by decide))
  have a8 := (a7).sub (((h.p13).cross (h.w2) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a9 := (a8).sub ((h.p13).cross (b.s10) h.scale (by decide) (by decide))
  have a10 := (a9).sub ((h.p15).mul (b.t8) h.scale (by decide) (by decide))
  have a11 := (a10).sub ((((h.p9).cross (h.v2) h.scale (by decide) (by decide)).mul (h.w4) h.scale (by decide) (by decide)).mul (b.t8) h.scale (by decide) (by decide))
  have a12 := (a11).sub (((h.p9).cross (h.v2) h.scale (by decide) (by decide)).mul (b.c12) h.scale (by decide) (by decide))
  have a13 := (a12).sub (((h.w3).mul (b.s10) h.scale (by decide) (by decide)).cross (b.s10) h.scale (by decide) (by decide))
  apply (a13).adjust
  · unfold raw6
    ring
  · unfold main6
    ring
  unfold corr6
  ring

#print axioms generic6

theorem physical6 [CharZero K] (d : Lower Y T V W P L O t c s r) (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L) (b : Band v μ δ I J t c s r) :
    Mark v μ δ I J 23 0 (main6 x μ t c s r) (corr6 x μ t c s r) := by
  have p := generic6 l h b
  rwa [d.sixth] at p

#print axioms main6
#print axioms corr6
#print axioms physical6

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
