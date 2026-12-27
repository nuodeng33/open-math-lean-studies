import SecondPoleLinkPeakExtraOcticBox
import SecondPoleLinkPeakExtraOcticLong4
import SecondPoleLinkPeakExtraFinalRow

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}


def raw4 (V W P O : ℕ→K) (t c s r : K) :=
  O 11-t*(P 7-P 11*V 4)+s*P 11*W 2-c*P 11+2*s*r

def raw5 (V W P L O : ℕ→K) (t c s : K) :=
  O 10-t^2*L 6+2*c*s-W 2*s^2-s*P 8-t*Upper.c0 V P

def raw6 (T V W P L O : ℕ→K) (t c s r : K) :=
  O 9-t^2*L 5+c*(2*r-V 6*P 11)-W 1*s^2+2*V 6*s*r-
    s*(P 7-P 11*T 8)-r*P 8+
    t*(V 5*P 8-P 5-W 2*P 7+P 11*(T 6-W 0*V 6))

def base7 (T V W P L O : ℕ→K) (t c s r : K) :=
  let a := -P 3-W 2*P 5-W 1*P 6-W 0*P 7+T 7*P 8
  O 7+t*a+t^2*(-L 3-W 1*L 6-W 2*L 5+P 11)-c*P 7+
    s*(-P 5+P 11*T 6)-r*P 6-2*t*(s*L 5+r*L 6)+2*c*(s*V 5+r*V 6)+
    s^2*(V 3-T 7)+2*s*r*V 4

def raw7 (Y T V W P L O : ℕ→K) (t c s r : K) :=
  base7 T V W P L O t c s r-Y 29*raw5 V W P L O t c s/4-
    Y 30*raw6 T V W P L O t c s r/4

structure Lower (Y T V W P L O : ℕ→K) (t c s r : K) : Prop where
  fourth : raw4 V W P O t c s r=0
  fifth : raw5 V W P L O t c s=0
  sixth : raw6 T V W P L O t c s r=0
  seventh : raw7 Y T V W P L O t c s r=0
  eighth : Final.row6 T V W P L O t c s=0
  ninth : Final.row5 T V W P L O t c s r=0
  tenth : Final.row3 T V W P L O t c s r=0

structure Band (v : Valuation K Γ) (μ : K) (δ I J : Γ) (t c s r : K) : Prop where
  t8 : Mark v μ δ I J 8 t (μ^2*t) 0
  c12 : Mark v μ δ I J 12 c (μ^3*c) 0
  s10 : Mark v μ δ I J 10 s (μ^2*s) 0
  r11 : Mark v μ δ I J 11 r (μ^2*r) 0

theorem Scale.band {t c s r : K} (h : Scale v μ δ I J)
    (ht : v (μ^2*t)≤1) (hc : v (μ^3*c)≤1)
    (hs : v (μ^2*s)≤I) (hr : v (μ^2*r)≤J) :
    Band v μ δ I J t c s r := by
  constructor
  · exact Mark.main (n:=8) h ht
  · exact Mark.main (n:=12) h hc
  · exact Mark.main (n:=10) h hs
  exact Mark.main (n:=11) h hr

#print axioms raw4
#print axioms raw5
#print axioms raw6
#print axioms base7
#print axioms raw7
#print axioms Lower
#print axioms Band
#print axioms Scale.band
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}
structure Point (R : Type) where
  a : R
  b : R
  f : R
  g : R
  s : R
  r : R
  t : R
  c : R
  n : R
  e : R
  P : R
  Q : R
  L : R
  d : R

def Point.map {R S : Type} (f : R→S) (w : Point R) : Point S :=
  ⟨f w.a,f w.b,f w.f,f w.g,f w.s,f w.r,f w.t,f w.c,f w.n,f w.e,f w.P,f w.Q,f w.L,f w.d⟩

def sample (x : Upper.Raw K) (μ t c s r A B : K) : Point K :=
  ⟨x.a/A,x.b/B,μ*x.f/A,μ*x.g/B,μ^2*s/A,μ^2*r/B,μ^2*t,μ^3*c,
    x.z*(x.y 27-7*x.y 30*x.y 29/8)/(A*B),μ*(3*x.e)/(A*B),
    μ*(-x.y 29/8)*A^2/B,μ*(x.y 25-7*x.y 29*x.y 28/8)/B,μ*x.z*(x.y 26-7*x.y 30*x.y 28/8)/A,μ*x.d⟩

#print axioms Point
#print axioms Point.map
#print axioms sample

def value4 {R : Type} [CommRing R] (w : Point R) :=
  54*w.L*w.b*w.d*w.t+9*w.L*w.d^2*w.g+1080*w.P*w.a^3*w.d*w.t+540*w.P*w.a^2*w.d^2*w.f+54*w.Q*w.a*w.d*w.t
  +9*w.Q*w.d^2*w.f+3240*w.a*w.b*w.d^2*w.t+360*w.a*w.d^3*w.g+360*w.b*w.d^3*w.f+27*w.d^2*w.n*w.t
  +54*w.r*w.s- 126*w.L*w.b*w.d^3- 5400*w.P*w.a^3*w.d^3- w.P*w.f^3- 126*w.Q*w.a*w.d^3- 6480*w.a*w.b*w.d^4
  - 9*w.c*w.e- 18*w.d^4*w.n- 18*w.d^3*w.e- 18*w.d^2*w.f*w.g- 18*w.f*w.g*w.t

theorem map4 {R S : Type} [CommRing R] [CommRing S] (u : R→+*S) (w : Point R) :
    u (value4 w)=value4 (Point.map u w) := by
  simp only [value4,Point.map,map_add,map_sub,map_mul,map_pow,map_ofNat]

#print axioms value4
#print axioms map4

def value5 {R : Type} [CommRing R] (w : Point R) :=
  3*w.L*w.d^2*w.t+120*w.a*w.d^3*w.t+6*w.c*w.s+7*w.d^4*w.f+12*w.d^3*w.s- 2*w.L*w.d^4- 96*w.a*w.d^5
  - 6*w.d^2*w.f*w.t- 3*w.f*w.t^2

theorem map5 {R S : Type} [CommRing R] [CommRing S] (u : R→+*S) (w : Point R) :
    u (value5 w)=value5 (Point.map u w) := by
  simp only [value5,Point.map,map_add,map_sub,map_mul,map_pow,map_ofNat]

#print axioms value5
#print axioms map5

def value6 {R : Type} [CommRing R] (w : Point R) :=
  180*w.P*w.a^2*w.d^2*w.t+40*w.P*w.a*w.d^3*w.f+3*w.P*w.s^2+3*w.Q*w.d^2*w.t+120*w.b*w.d^3*w.t+6*w.c*w.r
  +7*w.d^4*w.g+12*w.d^3*w.r- 360*w.P*w.a^2*w.d^4- w.P*w.d^2*w.f^2- w.P*w.f^2*w.t- 2*w.Q*w.d^4
  - 96*w.b*w.d^5- 6*w.d^2*w.g*w.t- 3*w.g*w.t^2

theorem map6 {R S : Type} [CommRing R] [CommRing S] (u : R→+*S) (w : Point R) :
    u (value6 w)=value6 (Point.map u w) := by
  simp only [value6,Point.map,map_add,map_sub,map_mul,map_pow,map_ofNat]

#print axioms value6
#print axioms map6

def value7 {R : Type} [CommRing R] (w : Point R) :=
  36*w.L*w.b*w.c*w.d+18*w.L*w.b*w.t^2+8*w.L*w.d^3*w.g+18*w.L*w.d^2*w.r+12*w.L*w.d*w.g*w.t
  +720*w.P*w.a^3*w.c*w.d+360*w.P*w.a^3*w.t^2+1080*w.P*w.a^2*w.d^2*w.s+720*w.P*w.a^2*w.d*w.f*w.t
  +84*w.P*w.a*w.d^2*w.f^2+36*w.Q*w.a*w.c*w.d+18*w.Q*w.a*w.t^2+8*w.Q*w.d^3*w.f+18*w.Q*w.d^2*w.s
  +12*w.Q*w.d*w.f*w.t+2160*w.a*w.b*w.c*w.d^2+2160*w.a*w.b*w.d*w.t^2+252*w.a*w.d^4*w.g+576*w.a*w.d^3*w.r
  +504*w.a*w.d^2*w.g*w.t+252*w.b*w.d^4*w.f+576*w.b*w.d^3*w.s+504*w.b*w.d^2*w.f*w.t+18*w.c*w.d^2*w.n
  +12*w.c*w.d*w.e+6*w.d^5*w.n+3*w.d^4*w.e+24*w.d^3*w.n*w.t+18*w.d^2*w.e*w.t+18*w.d*w.n*w.t^2+9*w.e*w.t^2
  - 126*w.L*w.b*w.d^4- 5400*w.P*w.a^3*w.d^4- 1440*w.P*w.a^3*w.d^2*w.t- 36*w.P*w.a*w.f^2*w.t
  - 36*w.P*w.a*w.s^2- 4*w.P*w.d*w.f^3- 6*w.P*w.f^2*w.s- 126*w.Q*w.a*w.d^4- 3888*w.a*w.b*w.d^5
  - 72*w.a*w.c*w.r- 108*w.a*w.g*w.t^2- 72*w.b*w.c*w.s- 108*w.b*w.f*w.t^2- 12*w.c*w.f*w.g
  - 16*w.d^3*w.f*w.g- 36*w.d^2*w.f*w.r- 36*w.d^2*w.g*w.s- 72*w.d*w.f*w.g*w.t- 72*w.d*w.r*w.s
  - 36*w.f*w.r*w.t- 36*w.g*w.s*w.t

theorem map7 {R S : Type} [CommRing R] [CommRing S] (u : R→+*S) (w : Point R) :
    u (value7 w)=value7 (Point.map u w) := by
  simp only [value7,Point.map,map_add,map_sub,map_mul,map_pow,map_ofNat]

#print axioms value7
#print axioms map7

def value8 {R : Type} [CommRing R] (w : Point R) :=
  3*w.L*w.c*w.d^2+w.L*w.d^5+4*w.L*w.d^3*w.t+3*w.L*w.d*w.t^2+120*w.a*w.c*w.d^3+36*w.a*w.d^6
  +168*w.a*w.d^4*w.t+108*w.a*w.d^2*w.t^2- 24*w.a*w.t^3- 6*w.c*w.d^2*w.f- 12*w.c*w.d*w.s- 6*w.c*w.f*w.t
  - 2*w.d^5*w.f- 3*w.d^4*w.s- 8*w.d^3*w.f*w.t- 18*w.d^2*w.s*w.t- 18*w.d*w.f*w.t^2- 9*w.s*w.t^2

theorem map8 {R S : Type} [CommRing R] [CommRing S] (u : R→+*S) (w : Point R) :
    u (value8 w)=value8 (Point.map u w) := by
  simp only [value8,Point.map,map_add,map_sub,map_mul,map_pow,map_ofNat]

#print axioms value8
#print axioms map8

def value9 {R : Type} [CommRing R] (w : Point R) :=
  540*w.P*w.a^2*w.c*w.d^2+540*w.P*w.a^2*w.d*w.t^2+126*w.P*w.a*w.d^4*w.f+288*w.P*w.a*w.d^3*w.s
  +252*w.P*w.a*w.d^2*w.f*w.t+9*w.Q*w.c*w.d^2+3*w.Q*w.d^5+12*w.Q*w.d^3*w.t+9*w.Q*w.d*w.t^2
  +360*w.b*w.c*w.d^3+108*w.b*w.d^6+504*w.b*w.d^4*w.t+324*w.b*w.d^2*w.t^2- 972*w.P*w.a^2*w.d^5
  - 36*w.P*w.a*w.c*w.s- 54*w.P*w.a*w.f*w.t^2- 3*w.P*w.c*w.f^2- 4*w.P*w.d^3*w.f^2- 18*w.P*w.d^2*w.f*w.s
  - 18*w.P*w.d*w.f^2*w.t- 18*w.P*w.d*w.s^2- 18*w.P*w.f*w.s*w.t- 72*w.b*w.t^3- 18*w.c*w.d^2*w.g
  - 36*w.c*w.d*w.r- 18*w.c*w.g*w.t- 6*w.d^5*w.g- 9*w.d^4*w.r- 24*w.d^3*w.g*w.t- 54*w.d^2*w.r*w.t
  - 54*w.d*w.g*w.t^2- 27*w.r*w.t^2

theorem map9 {R S : Type} [CommRing R] [CommRing S] (u : R→+*S) (w : Point R) :
    u (value9 w)=value9 (Point.map u w) := by
  simp only [value9,Point.map,map_add,map_sub,map_mul,map_pow,map_ofNat]

#print axioms value9
#print axioms map9

def value10 {R : Type} [CommRing R] (w : Point R) :=
  12*w.L*w.b*w.c*w.t+24*w.L*w.b*w.d^5+36*w.L*w.b*w.d*w.t^2+4*w.L*w.c*w.d*w.g+4*w.L*w.c*w.r
  +12*w.L*w.d^2*w.g*w.t+12*w.L*w.d*w.r*w.t+240*w.P*w.a^3*w.c*w.t+10320*w.P*w.a^3*w.d^5
  +1440*w.P*w.a^3*w.d*w.t^2+240*w.P*w.a^2*w.c*w.d*w.f+60*w.P*w.a^2*w.c*w.s+1332*w.P*w.a^2*w.d^2*w.f*w.t
  +720*w.P*w.a^2*w.d*w.s*w.t+112*w.P*w.a*w.d^3*w.f^2+204*w.P*w.a*w.d^2*w.f*w.s+60*w.P*w.a*w.d*w.s^2
  +12*w.Q*w.a*w.c*w.t+24*w.Q*w.a*w.d^5+36*w.Q*w.a*w.d*w.t^2+4*w.Q*w.c*w.d*w.f+4*w.Q*w.c*w.s
  +12*w.Q*w.d^2*w.f*w.t+12*w.Q*w.d*w.s*w.t+1440*w.a*w.b*w.c*w.d*w.t+3072*w.a*w.b*w.d^6
  +4176*w.a*w.b*w.d^2*w.t^2+204*w.a*w.c*w.d^2*w.g+120*w.a*w.c*w.d*w.r+672*w.a*w.d^3*w.g*w.t
  +612*w.a*w.d^2*w.r*w.t+204*w.b*w.c*w.d^2*w.f+120*w.b*w.c*w.d*w.s+672*w.b*w.d^3*w.f*w.t
  +612*w.b*w.d^2*w.s*w.t+12*w.c*w.d*w.n*w.t+4*w.c*w.e*w.t+20*w.d^4*w.f*w.g+28*w.d^3*w.f*w.r
  +28*w.d^3*w.g*w.s+24*w.d^2*w.n*w.t^2+36*w.d^2*w.r*w.s+9*w.d*w.e*w.t^2+2*w.n*w.t^3
  - 54*w.L*w.b*w.c*w.d^2- 168*w.L*w.b*w.d^3*w.t- 2*w.L*w.d^4*w.g- 2*w.L*w.d^3*w.r
  - 2280*w.P*w.a^3*w.c*w.d^2- 11760*w.P*w.a^3*w.d^3*w.t- 1914*w.P*w.a^2*w.d^4*w.f
  - 1680*w.P*w.a^2*w.d^3*w.s- 54*w.P*w.a^2*w.f*w.t^2- 6*w.P*w.a*w.c*w.f^2- 36*w.P*w.a*w.d*w.f^2*w.t
  - 36*w.P*w.a*w.f*w.s*w.t- 2*w.P*w.d^2*w.f^3- 6*w.P*w.d*w.f^2*w.s- 4*w.P*w.f*w.s^2
  - 54*w.Q*w.a*w.c*w.d^2- 168*w.Q*w.a*w.d^3*w.t- 2*w.Q*w.d^4*w.f- 2*w.Q*w.d^3*w.s
  - 3600*w.a*w.b*w.c*w.d^3- 11904*w.a*w.b*w.d^4*w.t- 48*w.a*w.b*w.t^3- 36*w.a*w.c*w.g*w.t
  - 252*w.a*w.d^5*w.g- 354*w.a*w.d^4*w.r- 108*w.a*w.d*w.g*w.t^2- 54*w.a*w.r*w.t^2- 36*w.b*w.c*w.f*w.t
  - 252*w.b*w.d^5*w.f- 354*w.b*w.d^4*w.s- 108*w.b*w.d*w.f*w.t^2- 54*w.b*w.s*w.t^2- 10*w.c*w.d^3*w.n
  - 6*w.c*w.d^2*w.e- 12*w.c*w.d*w.f*w.g- 8*w.c*w.f*w.r- 8*w.c*w.g*w.s- 2*w.d^6*w.n- w.d^5*w.e
  - 20*w.d^4*w.n*w.t- 14*w.d^3*w.e*w.t- 36*w.d^2*w.f*w.g*w.t- 36*w.d*w.f*w.r*w.t- 36*w.d*w.g*w.s*w.t
  - 24*w.r*w.s*w.t

theorem map10 {R S : Type} [CommRing R] [CommRing S] (u : R→+*S) (w : Point R) :
    u (value10 w)=value10 (Point.map u w) := by
  simp only [value10,Point.map,map_add,map_sub,map_mul,map_pow,map_ofNat]

#print axioms value10
#print axioms map10

structure System {R : Type} [CommRing R] (w : Point R) : Prop where
  e4 : value4 w=0
  e5 : value5 w=0
  e6 : value6 w=0
  e7 : value7 w=0
  e8 : value8 w=0
  e9 : value9 w=0
  e10 : value10 w=0

#print axioms System

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}

theorem rate (h : Scale v μ δ I J) (n m : ℕ) (a : n≠0) (b : m≠0) : v ((n:K)/(m:K))=1 := by
  rw [map_div₀,h.num n a,h.num m b,div_one]

#print axioms rate

theorem tailp18 [CharZero K] (a : Final.Tail T V P Q) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 18 (P 2) (1/8*x.y 30*(μ*x.d)^4*x.z+59*x.a*(μ*x.d)^4- 14/3*(μ*x.d)^3*(μ*x.f)) (103/768*x.y 30^3*(μ*x.d)^3*x.z^3+805/32*x.y 30^2*x.a*(μ*x.d)^3*x.z^2
      - 49/32*x.y 30^2*(μ*x.d)^2*(μ*x.f)*x.z^2- 5/12*x.y 30*x.y 28*(μ*x.d)^3*x.z
      - 321/4*x.y 30*x.a^2*(μ*x.d)^3*x.z+13/2*x.y 30*x.a*(μ*x.d)^2*(μ*x.f)*x.z
      - 1/12*x.y 30*(μ*x.d)*(μ*x.f)^2*x.z- 82*x.y 28*x.a*(μ*x.d)^3+5*x.y 28*(μ*x.d)^2*(μ*x.f)
      +1/3*x.y 26*(μ*x.d)^3*x.z- 1702/3*x.a^3*(μ*x.d)^3+78*x.a^2*(μ*x.d)^2*(μ*x.f)
      - 2*x.a*(μ*x.d)*(μ*x.f)^2- 1/27*(μ*x.f)^3) := by
  apply ((lowerq18 l h).sub ((h.t10).mul (h.v8) h.scale (by decide) (by decide))).adjust
  · linear_combination -a.q18
  · ring
  ring

#print axioms tailp18

theorem tailp19 [CharZero K] (a : Final.Tail T V P Q) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L) :
    Mark v μ δ I J 19 (P 1) (1/8*x.y 29*(μ*x.d)^4+59*x.b*(μ*x.d)^4- 14/3*(μ*x.d)^3*(μ*x.g)) (215/768*x.y 30^2*x.y 29*(μ*x.d)^3*x.z^2+815/32*x.y 30^2*x.b*(μ*x.d)^3*x.z^2
      - 25/16*x.y 30^2*(μ*x.d)^2*(μ*x.g)*x.z^2+125/48*x.y 30*x.y 29*x.a*(μ*x.d)^3*x.z
      - 25/96*x.y 30*x.y 29*(μ*x.d)^2*(μ*x.f)*x.z- 1/4*x.y 30*x.y 27*(μ*x.d)^3*x.z^2
      - 139/2*x.y 30*x.a*x.b*(μ*x.d)^3*x.z+4*x.y 30*x.a*(μ*x.d)^2*(μ*x.g)*x.z
      +7/4*x.y 30*x.b*(μ*x.d)^2*(μ*x.f)*x.z- 1/12*x.y 30*(μ*x.d)*(μ*x.f)*(μ*x.g)*x.z
      - 5/12*x.y 29*x.y 28*(μ*x.d)^3- 43/4*x.y 29*x.a^2*(μ*x.d)^3+3/4*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)
      - 82*x.y 28*x.b*(μ*x.d)^3+5*x.y 28*(μ*x.d)^2*(μ*x.g)- 10/3*x.y 27*x.a*(μ*x.d)^3*x.z
      +1/3*x.y 27*(μ*x.d)^2*(μ*x.f)*x.z+1/3*x.y 25*(μ*x.d)^3- 914*x.a^2*x.b*(μ*x.d)^3
      +36*x.a^2*(μ*x.d)^2*(μ*x.g)+82*x.a*x.b*(μ*x.d)^2*(μ*x.f)- 2*x.a*(μ*x.d)*(μ*x.f)*(μ*x.g)
      - 1/9*(μ*x.f)^2*(μ*x.g)) := by
  apply ((lowerq19 l h).sub ((h.t11).mul (h.v8) h.scale (by decide) (by decide))).adjust
  · linear_combination -a.q19
  · ring
  ring

#print axioms tailp19

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ U V M A B : Γ} {x y p q r s : K} {m n : ℕ}


structure Margin (M A B Z : Γ) : Prop where
  a : 0<A
  b : 0<B
  middle : M<1
  size : M*A^2<1
  label : Z<1
  target : Z≤A*B
  first : M*Z≤A
  second : M≤B
  last : M*A^2≤B

namespace Margin
variable {Z : Γ} (h : Margin M A B Z)
include h

theorem thin : M*A<1 := by
  rcases le_or_gt A 1 with e|e
  · exact (mul_le_of_le_one_right zero_le e).trans_lt h.middle
  exact (mul_le_mul_of_nonneg_left (le_self_pow₀ e.le (by decide : (2:ℕ)≠0)) zero_le).trans_lt h.size

theorem shift : M*A≤B := by
  rcases le_or_gt A 1 with e|e
  · exact (mul_le_of_le_one_right zero_le e).trans h.second
  exact (mul_le_mul_of_nonneg_left (le_self_pow₀ e.le (by decide : (2:ℕ)≠0)) zero_le).trans h.last

theorem a1 : M*A<A := mul_lt_of_lt_one_left h.a h.middle

theorem a3 : M*(A*A*A)<A := by
  rw [←mul_assoc M (A*A),←sq]
  exact mul_lt_of_lt_one_left h.a h.size

theorem a21 : M*(A*A*Z)<A := by
  rw [←mul_assoc M,←mul_assoc M]
  exact (mul_le_of_le_one_right zero_le h.label.le).trans_lt (mul_lt_of_lt_one_left h.a h.thin)

theorem a03 : M*(Z*Z*Z)<A := by
  rw [show M*(Z*Z*Z)=M*Z*(Z*Z) by ac_rfl]
  exact (mul_le_mul_of_nonneg_right h.first zero_le).trans_lt
    (mul_lt_of_lt_one_right h.a ((mul_le_of_le_one_right zero_le h.label.le).trans_lt h.label))

theorem b1 : M*B<B := mul_lt_of_lt_one_left h.b h.middle

theorem b02 : M*(Z*Z)<B := by
  refine (mul_le_mul_of_nonneg_right h.second zero_le).trans_lt ?_
  exact mul_lt_of_lt_one_right h.b ((mul_le_of_le_one_right zero_le h.label.le).trans_lt h.label)

theorem b11 : M*(A*Z)<B := by
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right h.shift zero_le).trans_lt (mul_lt_of_lt_one_right h.b h.label)

theorem b21 : M*(A*A*B)<B := by
  rw [←mul_assoc M (A*A),←sq]
  exact mul_lt_of_lt_one_left h.b h.size

theorem b111 : M*(A*B*Z)<B := by
  rw [←mul_assoc M,←mul_assoc M]
  exact (mul_le_of_le_one_right zero_le h.label.le).trans_lt (mul_lt_of_lt_one_left h.b h.thin)

theorem c1 : M*Z<A*B :=
  (mul_le_mul_of_nonneg_left h.target zero_le).trans_lt
    (mul_lt_of_lt_one_left (mul_pos h.a h.b) h.middle)

theorem c11 : M*(A*B)<A*B := mul_lt_of_lt_one_left (mul_pos h.a h.b) h.middle

theorem c03 : M*(B*Z*Z*Z)<A*B := by
  rw [show M*(B*Z*Z*Z)=M*(Z*Z*Z)*B by ac_rfl]
  exact mul_lt_mul_of_pos_right h.a03 h.b

theorem c12 : M*(A*Z*Z)<A*B := by
  rw [show M*(A*Z*Z)=A*(M*(Z*Z)) by ac_rfl]
  exact mul_lt_mul_of_pos_left h.b02 h.a

theorem c21 : M*(A*A*Z)<A*B := by
  rw [←mul_assoc M (A*A),←sq]
  exact (mul_le_mul_of_nonneg_left h.target zero_le).trans_lt
    (mul_lt_of_lt_one_left (mul_pos h.a h.b) h.size)

theorem c211 : M*(A*A*B*Z)<A*B := by
  rw [show M*(A*A*B*Z)=M*(A*A*Z)*B by ac_rfl]
  exact mul_lt_mul_of_pos_right h.a21 h.b

theorem c31 : M*(A*A*A*B)<A*B := by
  rw [←mul_assoc M]
  exact mul_lt_mul_of_pos_right h.a3 h.b

#print axioms thin
#print axioms shift
#print axioms a1
#print axioms a3
#print axioms a21
#print axioms a03
#print axioms b1
#print axioms b02
#print axioms b11
#print axioms b21
#print axioms b111
#print axioms c1
#print axioms c11
#print axioms c03
#print axioms c12
#print axioms c21
#print axioms c211
#print axioms c31
end Margin
#print axioms Margin

structure Size (v : Valuation K Γ) (A : Γ) (x : K) : Prop where
  le : v x≤A

structure Tiny (v : Valuation K Γ) (μ : K) (A : Γ) (x : K) : Prop where
  lt : v (μ*x)<A

theorem Size.mul (a : Size v A x) (b : Size v B y) : Size v (A*B) (x*y) :=
  ⟨by rw [map_mul];exact mul_le_mul a.le b.le zero_le zero_le⟩

theorem Size.tiny (a : Size v A x) (b : v μ*B<U) (e : A=B) : Tiny v μ U x := by
  subst B
  exact ⟨by rw [map_mul];exact (mul_le_mul_of_nonneg_left a.le zero_le).trans_lt b⟩

theorem Tiny.right (a : Tiny v μ A x) (b : v y≤1) : Tiny v μ A (x*y) := by
  constructor
  rw [←mul_assoc,map_mul]
  exact (mul_le_of_le_one_right zero_le b).trans_lt a.lt

theorem Tiny.add (a : Tiny v μ A x) (b : Tiny v μ A y) : Tiny v μ A (x+y) :=
  ⟨by rw [mul_add];exact v.map_add_lt a.lt b.lt⟩

theorem Tiny.sub (a : Tiny v μ A x) (b : Tiny v μ A y) : Tiny v μ A (x-y) :=
  ⟨by rw [mul_sub];exact v.map_sub_lt a.lt b.lt⟩

theorem Tiny.neg (a : Tiny v μ A x) : Tiny v μ A (-x) :=
  ⟨by rw [mul_neg,v.map_neg];exact a.lt⟩

theorem Mark.filtered (a : Mark v μ δ U V n 0 p r)
    (h : δ*width U V n≤A) (b : Tiny v μ A (r-s)) : v (p+μ*s)<A := by
  have c := a.line.rest.trans_le h
  rw [mul_zero,show (0:K)-p-μ*r= -(p+μ*r) by ring,v.map_neg] at c
  have q := v.map_sub_lt c b.lt
  rwa [show p+μ*r-μ*(r-s)=p+μ*s by ring] at q

#print axioms Size
#print axioms Tiny
#print axioms Size.mul
#print axioms Size.tiny
#print axioms Tiny.right
#print axioms Tiny.add
#print axioms Tiny.sub
#print axioms Tiny.neg
#print axioms Mark.filtered
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}


structure Radius (v : Valuation K Γ) (μ : K) (A B : Γ) (x : Upper.Raw K) (t c s r : K) : Prop where
  cond : Margin (v μ) A B (v x.z)
  num : ∀ j : ℕ, j≠0 → v (j:K)=1
  label : ∀ j, v (x.y j)≤1
  a : Size v A x.a
  b : Size v B x.b
  f : Size v A (μ*x.f)
  g : Size v B (μ*x.g)
  s : Size v A (μ^2*s)
  r : Size v B (μ^2*r)
  e : Size v (A*B) (μ*x.e)
  d : v (μ*x.d)≤1
  t : v (μ^2*t)≤1
  c : v (μ^3*c)≤1

namespace Radius
variable {t c s r : K} {A B : Γ} (u : Radius v μ A B x t c s r)
include u

omit u in
theorem z (v : Valuation K Γ) (x : Upper.Raw K) : Size v (v x.z) x.z := ⟨le_rfl⟩

theorem rational (n m : ℕ) (hn : n≠0) (hm : m≠0) : v ((n:K)/(m:K))≤1 := by
  rw [map_div₀,u.num n hn,u.num m hm,div_one]

theorem first {n : ℕ} {p q f : K} (h : Mark v μ δ I J n 0 p q)
    (k : δ*I*J≤A*B) (w : width I J n=I) (j : B≤J) (l : Tiny v μ A (q-f)) :
    v (p+μ*f)<A := by
  refine h.filtered ?_ l
  rw [w]
  exact (mul_le_mul_iff_left₀ u.cond.b).mp ((mul_le_mul_of_nonneg_left j zero_le).trans k)

theorem second {n : ℕ} {p q f : K} (h : Mark v μ δ I J n 0 p q)
    (k : δ*I*J≤A*B) (w : width I J n=J) (i : A≤I) (l : Tiny v μ B (q-f)) :
    v (p+μ*f)<B := by
  refine h.filtered ?_ l
  rw [w]
  apply (mul_le_mul_iff_right₀ u.cond.a).mp
  rw [mul_left_comm,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i zero_le) zero_le).trans k

omit u in
theorem both {n : ℕ} {p q f : K} (h : Mark v μ δ I J n 0 p q)
    (k : δ*I*J≤A*B) (w : width I J n=I*J) (l : Tiny v μ (A*B) (q-f)) :
    v (p+μ*f)<A*B := by
  refine h.filtered ?_ l
  rwa [w,←mul_assoc]

#print axioms z
#print axioms rational
#print axioms first
#print axioms second
#print axioms both
end Radius
#print axioms Radius
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}

variable {A B Δ : Γ} {t c s r : K}

/-- Relative error budget for the intermediate chart. At scale one these
are the original bounds. At a smaller scale the exceptional cubic in z
is paid for by the b-coordinate or by μ times the upper coefficient. -/
structure Narrow (v : Valuation K Γ) (μ : K) (A B : Γ) (x : Upper.Raw K) (Δ : Γ) : Prop where
  pos : 0<Δ
  b : Size v (Δ*B) x.b
  d : v (μ*x.d)≤Δ
  a1 : v μ*A<Δ*A
  a3 : v μ*(A*A*A)<Δ*A
  a21 : v μ*(A*A*v x.z)<Δ*A
  b1 : v μ*B<Δ*B
  b02 : v μ*(v x.z*v x.z)<Δ*B
  b11 : v μ*(A*v x.z)<Δ*B
  b21 : v μ*(A*A*B)<Δ*B
  b111 : v μ*(A*B*v x.z)<Δ*B
  c1 : v μ*v x.z<Δ*(A*B)
  c11 : v μ*(A*B)<Δ*(A*B)
  c12 : v μ*(A*v x.z*v x.z)<Δ*(A*B)
  c21 : v μ*(A*A*v x.z)<Δ*(A*B)
  c211 : v μ*(A*A*B*v x.z)<Δ*(A*B)
  c31 : v μ*(A*A*A*B)<Δ*(A*B)

theorem Radius.whole (h : Radius v μ A B x t c s r) : Narrow v μ A B x 1 := by
  constructor
  · exact zero_lt_one
  · rw [one_mul]
    exact h.b
  · exact h.d
  · rw [one_mul]
    exact h.cond.a1
  · rw [one_mul]
    exact h.cond.a3
  · rw [one_mul]
    exact h.cond.a21
  · rw [one_mul]
    exact h.cond.b1
  · rw [one_mul]
    exact h.cond.b02
  · rw [one_mul]
    exact h.cond.b11
  · rw [one_mul]
    exact h.cond.b21
  · rw [one_mul]
    exact h.cond.b111
  · rw [one_mul]
    exact h.cond.c1
  · rw [one_mul]
    exact h.cond.c11
  · rw [one_mul]
    exact h.cond.c12
  · rw [one_mul]
    exact h.cond.c21
  · rw [one_mul]
    exact h.cond.c211
  · rw [one_mul]
    exact h.cond.c31

theorem Radius.narrow (h : Radius v μ A B x t c s r)
    (e : v μ<Δ) (a : A≤1) (b : v x.b≤Δ*B) (d : v (μ*x.d)≤Δ) :
    Narrow v μ A B x Δ := by
  have z := h.cond.label.le
  have ab : A*B≤B := mul_le_of_le_one_left zero_le a
  have zb := h.cond.target.trans ab
  have aa : A*A≤1 := (mul_le_of_le_one_left zero_le a).trans a
  have aa' : A*A≤A := mul_le_of_le_one_left zero_le a
  have a1 := mul_lt_mul_of_pos_right e h.cond.a
  have b1 := mul_lt_mul_of_pos_right e h.cond.b
  have c1 := mul_lt_mul_of_pos_right e (mul_pos h.cond.a h.cond.b)
  have b02 : v x.z*v x.z≤B := (mul_le_of_le_one_right zero_le z).trans zb
  have a21 : A*A*v x.z≤A := (mul_le_of_le_one_right zero_le z).trans aa'
  have a3 : A*A*A≤A := mul_le_of_le_one_left zero_le aa
  refine ⟨zero_le.trans_lt e,⟨b⟩,d,a1,?_,?_,b1,?_,?_,?_,?_,?_,c1,?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left a3 zero_le).trans_lt a1
  · exact (mul_le_mul_of_nonneg_left a21 zero_le).trans_lt a1
  · exact (mul_le_mul_of_nonneg_left b02 zero_le).trans_lt b1
  · exact (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left zero_le a).trans zb)
      zero_le).trans_lt b1
  · exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left zero_le aa) zero_le).trans_lt b1
  · exact (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right zero_le z).trans ab)
      zero_le).trans_lt b1
  · exact (mul_le_mul_of_nonneg_left h.cond.target zero_le).trans_lt c1
  · rw [mul_assoc A]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b02 zero_le)
      zero_le).trans_lt c1
  · exact (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left zero_le aa).trans h.cond.target)
      zero_le).trans_lt c1
  · rw [mul_right_comm (A*A)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a21 zero_le)
      zero_le).trans_lt c1
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a3 zero_le)
    zero_le).trans_lt c1

theorem Narrow.c03 (w : Narrow v μ A B x Δ) (h : Margin (v μ) A B (v x.z)) :
    v μ*(Δ*B*v x.z*v x.z*v x.z)<Δ*(A*B) := by
  exact lt_of_eq_of_lt (by ac_rfl) (mul_lt_mul_of_pos_left h.c03 w.pos)

theorem Tiny.shrink {a b : K} (u : Tiny v μ A a) (k : v b≤Δ) (p : 0<Δ) :
    Tiny v μ (Δ*A) (a*b) := by
  constructor
  rw [←mul_assoc,map_mul,mul_comm Δ]
  exact (mul_le_mul_of_nonneg_left k zero_le).trans_lt (mul_lt_mul_of_pos_right u.lt p)

theorem Mark.refined {n : ℕ} {p q f : K}
    (h : Mark v μ δ I J n 0 p q) (k : δ*width I J n≤A)
    (a : 0<A) (d : δ<Δ) (l : Tiny v μ (Δ*A) (q-f)) :
    v (p+μ*f)<Δ*A := by
  have e := h.line.tight.trans_lt ((mul_le_mul_of_nonneg_left k zero_le).trans_lt
    (mul_lt_mul_of_pos_right d a))
  rw [mul_zero,show (0:K)-p-μ*q= -(p+μ*q) by ring,v.map_neg] at e
  have u := v.map_sub_lt e l.lt
  rwa [show p+μ*q-μ*(q-f)=p+μ*f by ring] at u

#print axioms Narrow
#print axioms Radius.whole
#print axioms Radius.narrow
#print axioms Narrow.c03
#print axioms Tiny.shrink
#print axioms Mark.refined
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
