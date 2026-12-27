import SecondPoleLinkPeakExtraOcticNarrow
import SecondPoleLinkPeakExtraOcticFactorsB

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}
variable {A B : Γ}

def valueM0 {R : Type} [CommRing R] (w : Point R) :=
  216*w.L*w.b*w.d^2+9120*w.P*w.a^3*w.d^2+24*w.P*w.a*w.f^2+216*w.Q*w.a*w.d^2+14400*w.a*w.b*w.d^3
  +40*w.d^3*w.n+48*w.d*w.f*w.g- 16*w.L*w.d*w.g- 960*w.P*w.a^2*w.d*w.f- 16*w.Q*w.d*w.f- 816*w.a*w.d^2*w.g
  - 816*w.b*w.d^2*w.f

theorem mapM0 {R S : Type} [CommRing R] [CommRing S] (u : R→+*S) (w : Point R) :
    u (valueM0 w)=valueM0 (Point.map u w) := by
  simp only [valueM0,Point.map,map_add,map_sub,map_mul,map_pow,map_ofNat]

#print axioms valueM0
#print axioms mapM0
def mainM0 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  - 35/3*x.y 30*x.y 29*(μ*x.d)^3*x.z+40/3*x.y 27*(μ*x.d)^3*x.z+4800*x.a*x.b*(μ*x.d)^3
      - 272*x.a*(μ*x.d)^2*(μ*x.g)- 272*x.b*(μ*x.d)^2*(μ*x.f)+16*(μ*x.d)*(μ*x.f)*(μ*x.g)
#print axioms mainM0
def corrM0 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  203/32*x.y 30^3*x.y 29*(μ*x.d)^2*x.z^3+315/16*x.y 30^3*x.b*(μ*x.d)^2*x.z^3
      - 35/24*x.y 30^3*(μ*x.d)*(μ*x.g)*x.z^3+1141/16*x.y 30^2*x.y 29*x.a*(μ*x.d)^2*x.z^2
      - 119/24*x.y 30^2*x.y 29*(μ*x.d)*(μ*x.f)*x.z^2- 27/4*x.y 30^2*x.y 27*(μ*x.d)^2*x.z^3
      +1575*x.y 30^2*x.a*x.b*(μ*x.d)^2*x.z^2- 237/4*x.y 30^2*x.a*(μ*x.d)*(μ*x.g)*x.z^2
      - 237/4*x.y 30^2*x.b*(μ*x.d)*(μ*x.f)*x.z^2+3/2*x.y 30^2*(μ*x.f)*(μ*x.g)*x.z^2
      - 21/2*x.y 30*x.y 29*x.y 28*(μ*x.d)^2*x.z+175*x.y 30*x.y 29*x.a^2*(μ*x.d)^2*x.z
      - 70/3*x.y 30*x.y 29*x.a*(μ*x.d)*(μ*x.f)*x.z+7/9*x.y 30*x.y 29*(μ*x.f)^2*x.z
      - 63*x.y 30*x.y 28*x.b*(μ*x.d)^2*x.z+14/3*x.y 30*x.y 28*(μ*x.d)*(μ*x.g)*x.z
      - 77*x.y 30*x.y 27*x.a*(μ*x.d)^2*x.z^2+16/3*x.y 30*x.y 27*(μ*x.d)*(μ*x.f)*x.z^2
      +12*x.y 30*x.y 25*(μ*x.d)^2*x.z- 5220*x.y 30*x.a^2*x.b*(μ*x.d)^2*x.z
      +188*x.y 30*x.a^2*(μ*x.d)*(μ*x.g)*x.z+308*x.y 30*x.a*x.b*(μ*x.d)*(μ*x.f)*x.z
      - 8*x.y 30*x.a*(μ*x.f)*(μ*x.g)*x.z- 3*x.y 30*x.b*(μ*x.f)^2*x.z- 63*x.y 29*x.y 28*x.a*(μ*x.d)^2
      +14/3*x.y 29*x.y 28*(μ*x.d)*(μ*x.f)+12*x.y 29*x.y 26*(μ*x.d)^2*x.z- 380*x.y 29*x.a^3*(μ*x.d)^2
      +40*x.y 29*x.a^2*(μ*x.d)*(μ*x.f)- x.y 29*x.a*(μ*x.f)^2- 5040*x.y 28*x.a*x.b*(μ*x.d)^2
      +192*x.y 28*x.a*(μ*x.d)*(μ*x.g)+192*x.y 28*x.b*(μ*x.d)*(μ*x.f)- 16/3*x.y 28*(μ*x.f)*(μ*x.g)
      - 200*x.y 27*x.a^2*(μ*x.d)^2*x.z+80/3*x.y 27*x.a*(μ*x.d)*(μ*x.f)*x.z- 8/9*x.y 27*(μ*x.f)^2*x.z
      +72*x.y 26*x.b*(μ*x.d)^2*x.z- 16/3*x.y 26*(μ*x.d)*(μ*x.g)*x.z+72*x.y 25*x.a*(μ*x.d)^2
      - 16/3*x.y 25*(μ*x.d)*(μ*x.f)- 16*x.y 23*(μ*x.d)^2*x.z- 23040*x.a^3*x.b*(μ*x.d)^2
      +1168/3*x.a^3*(μ*x.d)*(μ*x.g)+2736*x.a^2*x.b*(μ*x.d)*(μ*x.f)- 32*x.a^2*(μ*x.f)*(μ*x.g)
      - 224/3*x.a*x.b*(μ*x.f)^2
#print axioms corrM0
def errM0g0 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  x.b*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(315/16)
    -(μ*x.g)*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(35/24)
    +x.z*x.y 30*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*x.z*x.z*(203/32)
    -x.z*x.y 30*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*x.z*x.z*(27/4)
    -x.z*x.y 30*x.y 29*x.y 28*(μ*x.d)*(μ*x.d)*(21/2)
    +x.z*x.y 30*x.y 25*(μ*x.d)*(μ*x.d)*(12)
    +x.z*x.y 29*x.y 26*(μ*x.d)*(μ*x.d)*(12)
    -x.z*x.y 23*(μ*x.d)*(μ*x.d)*(16)
    +x.a*x.b*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*x.z*x.z*(1575)
    -x.a*x.b*x.y 28*(μ*x.d)*(μ*x.d)*(5040)
    -x.a*(μ*x.g)*x.y 30*x.y 30*(μ*x.d)*x.z*x.z*(237/4)
    +x.a*(μ*x.g)*x.y 28*(μ*x.d)*(192)
    -x.b*(μ*x.f)*x.y 30*x.y 30*(μ*x.d)*x.z*x.z*(237/4)
    +x.b*(μ*x.f)*x.y 28*(μ*x.d)*(192)
    +(μ*x.f)*(μ*x.g)*x.y 30*x.y 30*x.z*x.z*(3/2)
    -(μ*x.f)*(μ*x.g)*x.y 28*(16/3)
    +x.a*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(1141/16)
    -x.a*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(77)
    -(μ*x.f)*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(119/24)
    +(μ*x.f)*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(16/3)
    +x.a*x.a*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(175)
    -x.a*x.a*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(200)
    -x.a*(μ*x.f)*x.z*x.y 30*x.y 29*(μ*x.d)*(70/3)
    +x.a*(μ*x.f)*x.z*x.y 27*(μ*x.d)*(80/3)

theorem smallM0g0At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*(A*B)) (errM0g0 x μ t c s r) := by
  have x0 := ((((w.b).mul (Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny (w.c03 h.cond) (by ac_rfl)
  have h0 : v (315/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 315 16 (by decide) (by decide)
  have x1 := ((((h.g).mul (Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.c03 (by ac_rfl)
  have h1 : v (35/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 24 (by decide) (by decide)
  have x2 := ((Radius.z v x)).tiny w.c1 (by ac_rfl)
  have h2 : v (203/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 203 32 (by decide) (by decide)
  have h3 : v (27/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 27 4 (by decide) (by decide)
  have h4 : v (21/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 2 (by decide) (by decide)
  have h5 : v 12≤1 := by simpa only [Nat.cast_ofNat] using (h.num 12 (by decide)).le
  have h6 : v 16≤1 := by simpa only [Nat.cast_ofNat] using (h.num 16 (by decide)).le
  have x3 := ((h.a).mul h.b).tiny w.c11 (by ac_rfl)
  have h7 : v 1575≤1 := by simpa only [Nat.cast_ofNat] using (h.num 1575 (by decide)).le
  have h8 : v 5040≤1 := by simpa only [Nat.cast_ofNat] using (h.num 5040 (by decide)).le
  have x4 := ((h.a).mul h.g).tiny w.c11 (by ac_rfl)
  have h9 : v (237/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 237 4 (by decide) (by decide)
  have h10 : v 192≤1 := by simpa only [Nat.cast_ofNat] using (h.num 192 (by decide)).le
  have x5 := ((h.b).mul h.f).tiny w.c11 (by ac_rfl)
  have x6 := ((h.f).mul h.g).tiny w.c11 (by ac_rfl)
  have h11 : v (3/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have h12 : v (16/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 16 3 (by decide) (by decide)
  have x7 := (((h.a).mul (Radius.z v x)).mul (Radius.z v x)).tiny w.c12 (by ac_rfl)
  have h13 : v (1141/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 1141 16 (by decide) (by decide)
  have h14 : v 77≤1 := by simpa only [Nat.cast_ofNat] using (h.num 77 (by decide)).le
  have x8 := (((h.f).mul (Radius.z v x)).mul (Radius.z v x)).tiny w.c12 (by ac_rfl)
  have h15 : v (119/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 119 24 (by decide) (by decide)
  have x9 := (((h.a).mul h.a).mul (Radius.z v x)).tiny w.c21 (by ac_rfl)
  have h16 : v 175≤1 := by simpa only [Nat.cast_ofNat] using (h.num 175 (by decide)).le
  have h17 : v 200≤1 := by simpa only [Nat.cast_ofNat] using (h.num 200 (by decide)).le
  have x10 := (((h.a).mul h.f).mul (Radius.z v x)).tiny w.c21 (by ac_rfl)
  have h18 : v (70/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 70 3 (by decide) (by decide)
  have h19 : v (80/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 80 3 (by decide) (by decide)
  unfold errM0g0
  exact (((((((((((((((((((((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h0).sub
    ((((((x1).right (h.label 30)).right (h.label 30)).right (h.label 30)).shrink w.d w.pos).right h1)).add
    ((((((((((x2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h2)).sub
    (((((((((x2).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h3)).sub
    (((((((x2).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.d).right h.d).right h4)).add
    ((((((x2).right (h.label 30)).right (h.label 25)).right h.d).right h.d).right h5)).add
    ((((((x2).right (h.label 29)).right (h.label 26)).right h.d).right h.d).right h5)).sub
    (((((x2).right (h.label 23)).right h.d).right h.d).right h6)).add
    ((((((((x3).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h7)).sub
    (((((x3).right (h.label 28)).right h.d).right h.d).right h8)).sub
    (((((((x4).right (h.label 30)).right (h.label 30)).right h.d).right h.cond.label.le).right h.cond.label.le).right h9)).add
    ((((x4).right (h.label 28)).right h.d).right h10)).sub
    (((((((x5).right (h.label 30)).right (h.label 30)).right h.d).right h.cond.label.le).right h.cond.label.le).right h9)).add
    ((((x5).right (h.label 28)).right h.d).right h10)).add
    ((((((x6).right (h.label 30)).right (h.label 30)).right h.cond.label.le).right h.cond.label.le).right h11)).sub
    (((x6).right (h.label 28)).right h12)).add
    (((((((x7).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h13)).sub
    ((((((x7).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h14)).sub
    ((((((x8).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h15)).add
    (((((x8).right (h.label 30)).right (h.label 27)).right h.d).right h12)).add
    ((((((x9).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h16)).sub
    (((((x9).right (h.label 27)).right h.d).right h.d).right h17)).sub
    (((((x10).right (h.label 30)).right (h.label 29)).right h.d).right h18)).add
    ((((x10).right (h.label 27)).right h.d).right h19)

#print axioms smallM0g0At

theorem smallM0g0 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (errM0g0 x μ t c s r) := by
  simpa only [one_mul] using smallM0g0At h h.whole

#print axioms errM0g0
#print axioms smallM0g0

def errM0g1 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  (μ*x.f)*(μ*x.f)*x.z*x.y 30*x.y 29*(7/9)
    -(μ*x.f)*(μ*x.f)*x.z*x.y 27*(8/9)
    -x.a*x.a*x.b*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(5220)
    +x.a*x.a*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(188)
    +x.a*x.b*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(308)
    -x.a*(μ*x.f)*(μ*x.g)*x.z*x.y 30*(8)
    -x.b*(μ*x.f)*(μ*x.f)*x.z*x.y 30*(3)
    -x.a*x.a*x.a*x.b*(μ*x.d)*(μ*x.d)*(23040)
    +x.a*x.a*x.a*(μ*x.g)*(μ*x.d)*(1168/3)
    +x.a*x.a*x.b*(μ*x.f)*(μ*x.d)*(2736)
    -x.a*x.a*(μ*x.f)*(μ*x.g)*(32)
    -x.a*x.b*(μ*x.f)*(μ*x.f)*(224/3)

theorem smallM0g1At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*(A*B)) (errM0g1 x μ t c s r) := by
  have x0 := (((h.f).mul h.f).mul (Radius.z v x)).tiny w.c21 (by ac_rfl)
  have h0 : v (7/9:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 9 (by decide) (by decide)
  have h1 : v (8/9:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 8 9 (by decide) (by decide)
  have x1 := ((((h.a).mul h.a).mul h.b).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h2 : v 5220≤1 := by simpa only [Nat.cast_ofNat] using (h.num 5220 (by decide)).le
  have x2 := ((((h.a).mul h.a).mul h.g).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h3 : v 188≤1 := by simpa only [Nat.cast_ofNat] using (h.num 188 (by decide)).le
  have x3 := ((((h.a).mul h.b).mul h.f).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h4 : v 308≤1 := by simpa only [Nat.cast_ofNat] using (h.num 308 (by decide)).le
  have x4 := ((((h.a).mul h.f).mul h.g).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h5 : v 8≤1 := by simpa only [Nat.cast_ofNat] using (h.num 8 (by decide)).le
  have x5 := ((((h.b).mul h.f).mul h.f).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h6 : v 3≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3 (by decide)).le
  have x6 := ((((h.a).mul h.a).mul h.a).mul h.b).tiny w.c31 (by ac_rfl)
  have h7 : v 23040≤1 := by simpa only [Nat.cast_ofNat] using (h.num 23040 (by decide)).le
  have x7 := ((((h.a).mul h.a).mul h.a).mul h.g).tiny w.c31 (by ac_rfl)
  have h8 : v (1168/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 1168 3 (by decide) (by decide)
  have x8 := ((((h.a).mul h.a).mul h.b).mul h.f).tiny w.c31 (by ac_rfl)
  have h9 : v 2736≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2736 (by decide)).le
  have x9 := ((((h.a).mul h.a).mul h.f).mul h.g).tiny w.c31 (by ac_rfl)
  have h10 : v 32≤1 := by simpa only [Nat.cast_ofNat] using (h.num 32 (by decide)).le
  have x10 := ((((h.a).mul h.b).mul h.f).mul h.f).tiny w.c31 (by ac_rfl)
  have h11 : v (224/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 224 3 (by decide) (by decide)
  unfold errM0g1
  exact ((((((((((((((x0).right (h.label 30)).right (h.label 29)).right h0).sub
    (((x0).right (h.label 27)).right h1)).sub
    (((((x1).right (h.label 30)).right h.d).right h.d).right h2)).add
    ((((x2).right (h.label 30)).right h.d).right h3)).add
    ((((x3).right (h.label 30)).right h.d).right h4)).sub
    (((x4).right (h.label 30)).right h5)).sub
    (((x5).right (h.label 30)).right h6)).sub
    ((((x6).right h.d).right h.d).right h7)).add
    (((x7).right h.d).right h8)).add
    (((x8).right h.d).right h9)).sub
    ((x9).right h10)).sub
    ((x10).right h11)

#print axioms smallM0g1At

theorem smallM0g1 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (errM0g1 x μ t c s r) := by
  simpa only [one_mul] using smallM0g1At h h.whole

#print axioms errM0g1
#print axioms smallM0g1
def keepM0 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  - 63*x.y 30*x.y 28*x.b*(μ*x.d)^2*x.z+14/3*x.y 30*x.y 28*(μ*x.d)*(μ*x.g)*x.z
      - 63*x.y 29*x.y 28*x.a*(μ*x.d)^2+14/3*x.y 29*x.y 28*(μ*x.d)*(μ*x.f)- 380*x.y 29*x.a^3*(μ*x.d)^2
      +40*x.y 29*x.a^2*(μ*x.d)*(μ*x.f)- x.y 29*x.a*(μ*x.f)^2+72*x.y 26*x.b*(μ*x.d)^2*x.z
      - 16/3*x.y 26*(μ*x.d)*(μ*x.g)*x.z+72*x.y 25*x.a*(μ*x.d)^2- 16/3*x.y 25*(μ*x.d)*(μ*x.f)

theorem filterM0At [CharZero K] {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*(A*B)) (corrM0 x μ t c s r-keepM0 x μ t c s r) := by
  rw [show corrM0 x μ t c s r-keepM0 x μ t c s r=
      errM0g0 x μ t c s r+errM0g1 x μ t c s r by
        unfold corrM0 keepM0 errM0g0 errM0g1
        ring]
  exact (smallM0g0At h w).add (smallM0g1At h w)

#print axioms filterM0At

theorem filterM0 [CharZero K] (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (corrM0 x μ t c s r-keepM0 x μ t c s r) := by
  simpa only [one_mul] using filterM0At h h.whole

#print axioms keepM0
#print axioms filterM0

theorem clearM0 [CharZero K] (x : Upper.Raw K) (μ t c s r A B : K) (ha : A≠0) (hb : B≠0) :
    valueM0 (sample x μ t c s r A B)=3*((mainM0 x μ t c s r+μ*keepM0 x μ t c s r)/(A*B)) := by
  simp only [valueM0,sample,mainM0,keepM0]
  field_simp
  ring

theorem estimateM0 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0) {D E F Z : ℕ→K} (chain : Chain V W Q D E F Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) :
    v (μ^3*(3*(8*Z 0-Y 30*Upper.d0 V P-Y 29*Upper.c0 V P))/(A*B)-valueM0 (sample x μ t c s r A B))<1 := by
  have p : Mark v μ δ I J 17 (8*Z 0-Y 30*Upper.d0 V P-Y 29*Upper.c0 V P) (mainM0 x μ t c s r) (corrM0 x μ t c s r) := chain.m17 l h
  exact p.coefficient (show δ*width I J 17≤v (A*B) by rw [map_mul,show width I J 17=I*J from rfl,←mul_assoc];exact ab) (mul_ne_zero ha hb) (by rw [map_mul v A B];exact filterM0 k) (clearM0 x μ t c s r A B ha hb) h.three

#print axioms clearM0
#print axioms estimateM0

def valueM1 {R : Type} [CommRing R] (w : Point R) :=
  120*w.L*w.b*w.d+7200*w.P*w.a^3*w.d+120*w.Q*w.a*w.d+11520*w.a*w.b*w.d^2+32*w.f*w.g- 8*w.L*w.g
  - 480*w.P*w.a^2*w.f- 8*w.Q*w.f- 600*w.a*w.d*w.g- 600*w.b*w.d*w.f- 24*w.d^2*w.n

theorem mapM1 {R S : Type} [CommRing R] [CommRing S] (u : R→+*S) (w : Point R) :
    u (valueM1 w)=valueM1 (Point.map u w) := by
  simp only [valueM1,Point.map,map_add,map_sub,map_mul,map_pow,map_ofNat]

#print axioms valueM1
#print axioms mapM1
def mainM1 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  7*x.y 30*x.y 29*(μ*x.d)^2*x.z- 8*x.y 27*(μ*x.d)^2*x.z+3840*x.a*x.b*(μ*x.d)^2- 200*x.a*(μ*x.d)*(μ*x.g)
      - 200*x.b*(μ*x.d)*(μ*x.f)+32/3*(μ*x.f)*(μ*x.g)
#print axioms mainM1
def corrM1 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  35/16*x.y 30^3*x.y 29*(μ*x.d)*x.z^3+175/16*x.y 30^3*x.b*(μ*x.d)*x.z^3- 35/48*x.y 30^3*(μ*x.g)*x.z^3
      +497/16*x.y 30^2*x.y 29*x.a*(μ*x.d)*x.z^2- 119/48*x.y 30^2*x.y 29*(μ*x.f)*x.z^2
      - 5/2*x.y 30^2*x.y 27*(μ*x.d)*x.z^3+825*x.y 30^2*x.a*x.b*(μ*x.d)*x.z^2
      - 177/8*x.y 30^2*x.a*(μ*x.g)*x.z^2- 177/8*x.y 30^2*x.b*(μ*x.f)*x.z^2
      - 1/16*x.y 30^2*(μ*x.e)*x.z^2- 7*x.y 30*x.y 29*x.y 28*(μ*x.d)*x.z
      +49*x.y 30*x.y 29*x.a^2*(μ*x.d)*x.z- 35/3*x.y 30*x.y 29*x.a*(μ*x.f)*x.z
      - 35*x.y 30*x.y 28*x.b*(μ*x.d)*x.z+7/3*x.y 30*x.y 28*(μ*x.g)*x.z
      - 33*x.y 30*x.y 27*x.a*(μ*x.d)*x.z^2+8/3*x.y 30*x.y 27*(μ*x.f)*x.z^2
      - 3060*x.y 30*x.a^2*x.b*(μ*x.d)*x.z+70*x.y 30*x.a^2*(μ*x.g)*x.z+130*x.y 30*x.a*x.b*(μ*x.f)*x.z
      +5/2*x.y 30*x.a*(μ*x.e)*x.z- 35*x.y 29*x.y 28*x.a*(μ*x.d)+7/3*x.y 29*x.y 28*(μ*x.f)
      - 300*x.y 29*x.a^3*(μ*x.d)+20*x.y 29*x.a^2*(μ*x.f)+8*x.y 28*x.y 27*(μ*x.d)*x.z
      - 2640*x.y 28*x.a*x.b*(μ*x.d)+72*x.y 28*x.a*(μ*x.g)+72*x.y 28*x.b*(μ*x.f)
      - 56*x.y 27*x.a^2*(μ*x.d)*x.z+40/3*x.y 27*x.a*(μ*x.f)*x.z+40*x.y 26*x.b*(μ*x.d)*x.z
      - 8/3*x.y 26*(μ*x.g)*x.z+40*x.y 25*x.a*(μ*x.d)- 8/3*x.y 25*(μ*x.f)- 8320*x.a^3*x.b*(μ*x.d)
      - 280/3*x.a^3*(μ*x.g)+1080*x.a^2*x.b*(μ*x.f)
#print axioms corrM1
def errM1g0 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  x.b*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(175/16)
    -(μ*x.g)*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(35/48)
    +x.z*x.y 30*x.y 30*x.y 30*x.y 29*(μ*x.d)*x.z*x.z*(35/16)
    -x.z*x.y 30*x.y 30*x.y 27*(μ*x.d)*x.z*x.z*(5/2)
    -x.z*x.y 30*x.y 29*x.y 28*(μ*x.d)*(7)
    +x.z*x.y 28*x.y 27*(μ*x.d)*(8)
    +x.a*x.b*x.y 30*x.y 30*(μ*x.d)*x.z*x.z*(825)
    -x.a*x.b*x.y 28*(μ*x.d)*(2640)
    -x.a*(μ*x.g)*x.y 30*x.y 30*x.z*x.z*(177/8)
    +x.a*(μ*x.g)*x.y 28*(72)
    -x.b*(μ*x.f)*x.y 30*x.y 30*x.z*x.z*(177/8)
    +x.b*(μ*x.f)*x.y 28*(72)
    -(μ*x.e)*x.y 30*x.y 30*x.z*x.z*(1/16)
    +x.a*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(497/16)
    -x.a*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(33)
    -(μ*x.f)*x.z*x.z*x.y 30*x.y 30*x.y 29*(119/48)
    +(μ*x.f)*x.z*x.z*x.y 30*x.y 27*(8/3)
    +x.a*x.a*x.z*x.y 30*x.y 29*(μ*x.d)*(49)
    -x.a*x.a*x.z*x.y 27*(μ*x.d)*(56)
    -x.a*(μ*x.f)*x.z*x.y 30*x.y 29*(35/3)
    +x.a*(μ*x.f)*x.z*x.y 27*(40/3)
    -x.a*x.a*x.b*x.z*x.y 30*(μ*x.d)*(3060)
    +x.a*x.a*(μ*x.g)*x.z*x.y 30*(70)
    +x.a*x.b*(μ*x.f)*x.z*x.y 30*(130)

theorem smallM1g0 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (errM1g0 x μ t c s r) := by
  have x0 := ((((h.b).mul (Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.c03 (by ac_rfl)
  have h0 : v (175/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 175 16 (by decide) (by decide)
  have x1 := ((((h.g).mul (Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.c03 (by ac_rfl)
  have h1 : v (35/48:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 48 (by decide) (by decide)
  have x2 := ((Radius.z v x)).tiny h.cond.c1 (by ac_rfl)
  have h2 : v (35/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 16 (by decide) (by decide)
  have h3 : v (5/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 2 (by decide) (by decide)
  have h4 : v 7≤1 := by simpa only [Nat.cast_ofNat] using (h.num 7 (by decide)).le
  have h5 : v 8≤1 := by simpa only [Nat.cast_ofNat] using (h.num 8 (by decide)).le
  have x3 := ((h.a).mul h.b).tiny h.cond.c11 (by ac_rfl)
  have h6 : v 825≤1 := by simpa only [Nat.cast_ofNat] using (h.num 825 (by decide)).le
  have h7 : v 2640≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2640 (by decide)).le
  have x4 := ((h.a).mul h.g).tiny h.cond.c11 (by ac_rfl)
  have h8 : v (177/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 177 8 (by decide) (by decide)
  have h9 : v 72≤1 := by simpa only [Nat.cast_ofNat] using (h.num 72 (by decide)).le
  have x5 := ((h.b).mul h.f).tiny h.cond.c11 (by ac_rfl)
  have x6 := (h.e).tiny h.cond.c11 (by ac_rfl)
  have h10 : v (1/16:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 16 (by decide) (by decide)
  have x7 := (((h.a).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.c12 (by ac_rfl)
  have h11 : v (497/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 497 16 (by decide) (by decide)
  have h12 : v 33≤1 := by simpa only [Nat.cast_ofNat] using (h.num 33 (by decide)).le
  have x8 := (((h.f).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.c12 (by ac_rfl)
  have h13 : v (119/48:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 119 48 (by decide) (by decide)
  have h14 : v (8/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 8 3 (by decide) (by decide)
  have x9 := (((h.a).mul h.a).mul (Radius.z v x)).tiny h.cond.c21 (by ac_rfl)
  have h15 : v 49≤1 := by simpa only [Nat.cast_ofNat] using (h.num 49 (by decide)).le
  have h16 : v 56≤1 := by simpa only [Nat.cast_ofNat] using (h.num 56 (by decide)).le
  have x10 := (((h.a).mul h.f).mul (Radius.z v x)).tiny h.cond.c21 (by ac_rfl)
  have h17 : v (35/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 3 (by decide) (by decide)
  have h18 : v (40/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 40 3 (by decide) (by decide)
  have x11 := ((((h.a).mul h.a).mul h.b).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h19 : v 3060≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3060 (by decide)).le
  have x12 := ((((h.a).mul h.a).mul h.g).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h20 : v 70≤1 := by simpa only [Nat.cast_ofNat] using (h.num 70 (by decide)).le
  have x13 := ((((h.a).mul h.b).mul h.f).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h21 : v 130≤1 := by simpa only [Nat.cast_ofNat] using (h.num 130 (by decide)).le
  unfold errM1g0
  exact ((((((((((((((((((((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.d).right h0).sub
    (((((x1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h1)).add
    (((((((((x2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.cond.label.le).right h.cond.label.le).right h2)).sub
    ((((((((x2).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.d).right h.cond.label.le).right h.cond.label.le).right h3)).sub
    ((((((x2).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.d).right h4)).add
    (((((x2).right (h.label 28)).right (h.label 27)).right h.d).right h5)).add
    (((((((x3).right (h.label 30)).right (h.label 30)).right h.d).right h.cond.label.le).right h.cond.label.le).right h6)).sub
    ((((x3).right (h.label 28)).right h.d).right h7)).sub
    ((((((x4).right (h.label 30)).right (h.label 30)).right h.cond.label.le).right h.cond.label.le).right h8)).add
    (((x4).right (h.label 28)).right h9)).sub
    ((((((x5).right (h.label 30)).right (h.label 30)).right h.cond.label.le).right h.cond.label.le).right h8)).add
    (((x5).right (h.label 28)).right h9)).sub
    ((((((x6).right (h.label 30)).right (h.label 30)).right h.cond.label.le).right h.cond.label.le).right h10)).add
    ((((((x7).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h11)).sub
    (((((x7).right (h.label 30)).right (h.label 27)).right h.d).right h12)).sub
    (((((x8).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h13)).add
    ((((x8).right (h.label 30)).right (h.label 27)).right h14)).add
    (((((x9).right (h.label 30)).right (h.label 29)).right h.d).right h15)).sub
    ((((x9).right (h.label 27)).right h.d).right h16)).sub
    ((((x10).right (h.label 30)).right (h.label 29)).right h17)).add
    (((x10).right (h.label 27)).right h18)).sub
    ((((x11).right (h.label 30)).right h.d).right h19)).add
    (((x12).right (h.label 30)).right h20)).add
    (((x13).right (h.label 30)).right h21)

#print axioms errM1g0
#print axioms smallM1g0

def errM1g1 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  x.a*(μ*x.e)*x.z*x.y 30*(5/2)
    -x.a*x.a*x.a*x.b*(μ*x.d)*(8320)
    -x.a*x.a*x.a*(μ*x.g)*(280/3)
    +x.a*x.a*x.b*(μ*x.f)*(1080)

theorem smallM1g1 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (errM1g1 x μ t c s r) := by
  have x0 := (((h.a).mul h.e).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h0 : v (5/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 2 (by decide) (by decide)
  have x1 := ((((h.a).mul h.a).mul h.a).mul h.b).tiny h.cond.c31 (by ac_rfl)
  have h1 : v 8320≤1 := by simpa only [Nat.cast_ofNat] using (h.num 8320 (by decide)).le
  have x2 := ((((h.a).mul h.a).mul h.a).mul h.g).tiny h.cond.c31 (by ac_rfl)
  have h2 : v (280/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 280 3 (by decide) (by decide)
  have x3 := ((((h.a).mul h.a).mul h.b).mul h.f).tiny h.cond.c31 (by ac_rfl)
  have h3 : v 1080≤1 := by simpa only [Nat.cast_ofNat] using (h.num 1080 (by decide)).le
  unfold errM1g1
  exact (((((x0).right (h.label 30)).right h0).sub
    (((x1).right h.d).right h1)).sub
    ((x2).right h2)).add
    ((x3).right h3)

#print axioms errM1g1
#print axioms smallM1g1
def keepM1 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  - 35*x.y 30*x.y 28*x.b*(μ*x.d)*x.z+7/3*x.y 30*x.y 28*(μ*x.g)*x.z- 35*x.y 29*x.y 28*x.a*(μ*x.d)
      +7/3*x.y 29*x.y 28*(μ*x.f)- 300*x.y 29*x.a^3*(μ*x.d)+20*x.y 29*x.a^2*(μ*x.f)
      +40*x.y 26*x.b*(μ*x.d)*x.z- 8/3*x.y 26*(μ*x.g)*x.z+40*x.y 25*x.a*(μ*x.d)- 8/3*x.y 25*(μ*x.f)

theorem filterM1 [CharZero K] (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (corrM1 x μ t c s r-keepM1 x μ t c s r) := by
  rw [show corrM1 x μ t c s r-keepM1 x μ t c s r=
      errM1g0 x μ t c s r+errM1g1 x μ t c s r by
        unfold corrM1 keepM1 errM1g0 errM1g1
        ring]
  exact (smallM1g0 h).add (smallM1g1 h)

#print axioms keepM1
#print axioms filterM1

theorem clearM1 [CharZero K] (x : Upper.Raw K) (μ t c s r A B : K) (ha : A≠0) (hb : B≠0) :
    valueM1 (sample x μ t c s r A B)=3*((mainM1 x μ t c s r+μ*keepM1 x μ t c s r)/(A*B)) := by
  simp only [valueM1,sample,mainM1,keepM1]
  field_simp
  ring

theorem estimateM1 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0) {D E F Z : ℕ→K} (chain : Chain V W Q D E F Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) :
    v (μ^2*(3*(8*Z 1-Y 30*Upper.d1 V W P L-Y 29*Upper.c1 V W L))/(A*B)-valueM1 (sample x μ t c s r A B))<1 := by
  have p : Mark v μ δ I J 13 (8*Z 1-Y 30*Upper.d1 V W P L-Y 29*Upper.c1 V W L) (mainM1 x μ t c s r) (corrM1 x μ t c s r) := chain.m13 l h
  exact p.coefficient (show δ*width I J 13≤v (A*B) by rw [map_mul,show width I J 13=I*J from rfl,←mul_assoc];exact ab) (mul_ne_zero ha hb) (by rw [map_mul v A B];exact filterM1 k) (clearM1 x μ t c s r A B ha hb) h.three

#print axioms clearM1
#print axioms estimateM1

def valueM2 {R : Type} [CommRing R] (w : Point R) :=
  40*w.L*w.b+2400*w.P*w.a^3+40*w.Q*w.a+4800*w.a*w.b*w.d- 200*w.a*w.g- 200*w.b*w.f- 40*w.d*w.n

theorem mapM2 {R S : Type} [CommRing R] [CommRing S] (u : R→+*S) (w : Point R) :
    u (valueM2 w)=valueM2 (Point.map u w) := by
  simp only [valueM2,Point.map,map_add,map_sub,map_mul,map_pow,map_ofNat]

#print axioms valueM2
#print axioms mapM2
def mainM2 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  35/3*x.y 30*x.y 29*(μ*x.d)*x.z- 40/3*x.y 27*(μ*x.d)*x.z+1600*x.a*x.b*(μ*x.d)- 200/3*x.a*(μ*x.g)
      - 200/3*x.b*(μ*x.f)
#print axioms mainM2
def corrM2 (x : Upper.Raw K) (_μ _t _c _s _r : K) :=
  35/24*x.y 30^3*x.y 29*x.z^3+175/48*x.y 30^3*x.b*x.z^3+385/48*x.y 30^2*x.y 29*x.a*x.z^2
      - 5/3*x.y 30^2*x.y 27*x.z^3+175*x.y 30^2*x.a*x.b*x.z^2- 14/3*x.y 30*x.y 29*x.y 28*x.z
      - 35/3*x.y 30*x.y 29*x.a^2*x.z- 35/3*x.y 30*x.y 28*x.b*x.z- 25/3*x.y 30*x.y 27*x.a*x.z^2
      - 700*x.y 30*x.a^2*x.b*x.z- 35/3*x.y 29*x.y 28*x.a- 100*x.y 29*x.a^3+16/3*x.y 28*x.y 27*x.z
      - 560*x.y 28*x.a*x.b+40/3*x.y 27*x.a^2*x.z+40/3*x.y 26*x.b*x.z+40/3*x.y 25*x.a+3200/3*x.a^3*x.b
#print axioms corrM2
def errM2g0 (x : Upper.Raw K) (_μ _t _c _s _r : K) :=
  x.b*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(175/48)
    +x.z*x.y 30*x.y 30*x.y 30*x.y 29*x.z*x.z*(35/24)
    -x.z*x.y 30*x.y 30*x.y 27*x.z*x.z*(5/3)
    -x.z*x.y 30*x.y 29*x.y 28*(14/3)
    +x.z*x.y 28*x.y 27*(16/3)
    +x.a*x.b*x.y 30*x.y 30*x.z*x.z*(175)
    -x.a*x.b*x.y 28*(560)
    +x.a*x.z*x.z*x.y 30*x.y 30*x.y 29*(385/48)
    -x.a*x.z*x.z*x.y 30*x.y 27*(25/3)
    -x.a*x.a*x.z*x.y 30*x.y 29*(35/3)
    +x.a*x.a*x.z*x.y 27*(40/3)
    -x.a*x.a*x.b*x.z*x.y 30*(700)
    +x.a*x.a*x.a*x.b*(3200/3)

theorem smallM2g0 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (errM2g0 x μ t c s r) := by
  have x0 := ((((h.b).mul (Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.c03 (by ac_rfl)
  have h0 : v (175/48:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 175 48 (by decide) (by decide)
  have x1 := ((Radius.z v x)).tiny h.cond.c1 (by ac_rfl)
  have h1 : v (35/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 24 (by decide) (by decide)
  have h2 : v (5/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 3 (by decide) (by decide)
  have h3 : v (14/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 14 3 (by decide) (by decide)
  have h4 : v (16/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 16 3 (by decide) (by decide)
  have x2 := ((h.a).mul h.b).tiny h.cond.c11 (by ac_rfl)
  have h5 : v 175≤1 := by simpa only [Nat.cast_ofNat] using (h.num 175 (by decide)).le
  have h6 : v 560≤1 := by simpa only [Nat.cast_ofNat] using (h.num 560 (by decide)).le
  have x3 := (((h.a).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.c12 (by ac_rfl)
  have h7 : v (385/48:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 385 48 (by decide) (by decide)
  have h8 : v (25/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 25 3 (by decide) (by decide)
  have x4 := (((h.a).mul h.a).mul (Radius.z v x)).tiny h.cond.c21 (by ac_rfl)
  have h9 : v (35/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 3 (by decide) (by decide)
  have h10 : v (40/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 40 3 (by decide) (by decide)
  have x5 := ((((h.a).mul h.a).mul h.b).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h11 : v 700≤1 := by simpa only [Nat.cast_ofNat] using (h.num 700 (by decide)).le
  have x6 := ((((h.a).mul h.a).mul h.a).mul h.b).tiny h.cond.c31 (by ac_rfl)
  have h12 : v (3200/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3200 3 (by decide) (by decide)
  unfold errM2g0
  exact ((((((((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h0).add
    ((((((((x1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.cond.label.le).right h.cond.label.le).right h1)).sub
    (((((((x1).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.cond.label.le).right h.cond.label.le).right h2)).sub
    (((((x1).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h3)).add
    ((((x1).right (h.label 28)).right (h.label 27)).right h4)).add
    ((((((x2).right (h.label 30)).right (h.label 30)).right h.cond.label.le).right h.cond.label.le).right h5)).sub
    (((x2).right (h.label 28)).right h6)).add
    (((((x3).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h7)).sub
    ((((x3).right (h.label 30)).right (h.label 27)).right h8)).sub
    ((((x4).right (h.label 30)).right (h.label 29)).right h9)).add
    (((x4).right (h.label 27)).right h10)).sub
    (((x5).right (h.label 30)).right h11)).add
    ((x6).right h12)

#print axioms errM2g0
#print axioms smallM2g0
def keepM2 (x : Upper.Raw K) (_μ _t _c _s _r : K) :=
  - 35/3*x.y 30*x.y 28*x.b*x.z- 35/3*x.y 29*x.y 28*x.a- 100*x.y 29*x.a^3+40/3*x.y 26*x.b*x.z
      +40/3*x.y 25*x.a

theorem filterM2 [CharZero K] (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (corrM2 x μ t c s r-keepM2 x μ t c s r) := by
  rw [show corrM2 x μ t c s r-keepM2 x μ t c s r=
      errM2g0 x μ t c s r by
        unfold corrM2 keepM2 errM2g0
        ring]
  exact smallM2g0 h

#print axioms keepM2
#print axioms filterM2

theorem clearM2 [CharZero K] (x : Upper.Raw K) (μ t c s r A B : K) (ha : A≠0) (hb : B≠0) :
    valueM2 (sample x μ t c s r A B)=3*((mainM2 x μ t c s r+μ*keepM2 x μ t c s r)/(A*B)) := by
  simp only [valueM2,sample,mainM2,keepM2]
  field_simp
  ring

theorem estimateM2 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0) {D E F Z : ℕ→K} (chain : Chain V W Q D E F Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) :
    v (μ^1*(3*(8*Z 2-Y 30*Upper.d2 V W L-Y 29*Upper.c2 V W L))/(A*B)-valueM2 (sample x μ t c s r A B))<1 := by
  have p : Mark v μ δ I J 9 (8*Z 2-Y 30*Upper.d2 V W L-Y 29*Upper.c2 V W L) (mainM2 x μ t c s r) (corrM2 x μ t c s r) := chain.m9 l h
  exact p.coefficient (show δ*width I J 9≤v (A*B) by rw [map_mul,show width I J 9=I*J from rfl,←mul_assoc];exact ab) (mul_ne_zero ha hb) (by rw [map_mul v A B];exact filterM2 k) (clearM2 x μ t c s r A B ha hb) h.three

#print axioms clearM2
#print axioms estimateM2

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
