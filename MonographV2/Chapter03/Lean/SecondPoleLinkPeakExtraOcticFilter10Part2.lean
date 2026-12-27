import SecondPoleLinkPeakExtraOcticFilter10Part0

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}
variable {A B : Γ}
def err10g5 (x : Upper.Raw K) (μ t c s _r : K) :=
  -((μ*x.f)*x.z*x.z*x.y 30*x.y 27*(μ^3*c)*(μ*x.d)*(2/3))
    +(μ*x.f)*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/36)
    -(μ*x.f)*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ^2*t)*(5/3)
    +(μ*x.f)*x.z*x.z*x.y 30*x.y 27*(μ^2*t)*(μ^2*t)*(1/24)
    +(μ^2*s)*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ^3*c)*(535/768)
    +(μ^2*s)*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(5/192)
    +(μ^2*s)*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ^2*t)*(105/64)
    -(μ^2*s)*x.z*x.z*x.y 30*x.y 27*(μ^3*c)*(3/4)
    -(μ^2*s)*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/24)
    -(μ^2*s)*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ^2*t)*(7/4)
    -x.a*x.a*x.z*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)*(μ*x.d)*(175/8)
    +x.a*x.a*x.z*x.y 30*x.y 29*(μ^3*c)*(μ^2*t)*(21/8)
    +x.a*x.a*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(287/16)
    -x.a*x.a*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(1099/12)
    +x.a*x.a*x.z*x.y 30*x.y 29*(μ*x.d)*(μ^2*t)*(μ^2*t)*(147/16)
    +x.a*x.a*x.z*x.y 27*(μ^3*c)*(μ*x.d)*(μ*x.d)*(25)
    -x.a*x.a*x.z*x.y 27*(μ^3*c)*(μ^2*t)*(3)
    -x.a*x.a*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(41/2)
    +x.a*x.a*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(314/3)
    -x.a*x.a*x.z*x.y 27*(μ*x.d)*(μ^2*t)*(μ^2*t)*(21/2)
    +x.a*(μ*x.f)*x.z*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)*(35/12)
    -x.a*(μ*x.f)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(343/72)
    +x.a*(μ*x.f)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ^2*t)*(343/24)
    -x.a*(μ*x.f)*x.z*x.y 30*x.y 29*(μ^2*t)*(μ^2*t)*(7/8)

theorem small10g5 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err10g5 x μ t c s r) := by
  have x0 := (((h.f).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.c12 (by ac_rfl)
  have h0 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have h1 : v (1/36:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 36 (by decide) (by decide)
  have h2 : v (5/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 3 (by decide) (by decide)
  have h3 : v (1/24:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 24 (by decide) (by decide)
  have x1 := (((h.s).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.c12 (by ac_rfl)
  have h4 : v (535/768:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 535 768 (by decide) (by decide)
  have h5 : v (5/192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 192 (by decide) (by decide)
  have h6 : v (105/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 105 64 (by decide) (by decide)
  have h7 : v (3/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have h8 : v (7/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  have x2 := (((h.a).mul h.a).mul (Radius.z v x)).tiny h.cond.c21 (by ac_rfl)
  have h9 : v (175/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 175 8 (by decide) (by decide)
  have h10 : v (21/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 8 (by decide) (by decide)
  have h11 : v (287/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 287 16 (by decide) (by decide)
  have h12 : v (1099/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 1099 12 (by decide) (by decide)
  have h13 : v (147/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 147 16 (by decide) (by decide)
  have h14 : v 25≤1 := by simpa only [Nat.cast_ofNat] using (h.num 25 (by decide)).le
  have h15 : v 3≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3 (by decide)).le
  have h16 : v (41/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 41 2 (by decide) (by decide)
  have h17 : v (314/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 314 3 (by decide) (by decide)
  have h18 : v (21/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 2 (by decide) (by decide)
  have x3 := (((h.a).mul h.f).mul (Radius.z v x)).tiny h.cond.c21 (by ac_rfl)
  have h19 : v (35/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 12 (by decide) (by decide)
  have h20 : v (343/72:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 343 72 (by decide) (by decide)
  have h21 : v (343/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 343 24 (by decide) (by decide)
  have h22 : v (7/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  unfold err10g5
  exact (((((((((((((((((((((((((((((x0).right (h.label 30)).right (h.label 27)).right h.c).right h.d).right h0).neg).add
    ((((((((x0).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.d).right h.d).right h1)).sub
    (((((((x0).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.t).right h2)).add
    ((((((x0).right (h.label 30)).right (h.label 27)).right h.t).right h.t).right h3)).add
    ((((((x1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.c).right h4)).add
    ((((((((x1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h5)).add
    (((((((x1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.t).right h6)).sub
    (((((x1).right (h.label 30)).right (h.label 27)).right h.c).right h7)).sub
    (((((((x1).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.d).right h3)).sub
    ((((((x1).right (h.label 30)).right (h.label 27)).right h.d).right h.t).right h8)).sub
    (((((((x2).right (h.label 30)).right (h.label 29)).right h.c).right h.d).right h.d).right h9)).add
    ((((((x2).right (h.label 30)).right (h.label 29)).right h.c).right h.t).right h10)).add
    (((((((((x2).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.d).right h.d).right h11)).sub
    ((((((((x2).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.t).right h12)).add
    (((((((x2).right (h.label 30)).right (h.label 29)).right h.d).right h.t).right h.t).right h13)).add
    ((((((x2).right (h.label 27)).right h.c).right h.d).right h.d).right h14)).sub
    (((((x2).right (h.label 27)).right h.c).right h.t).right h15)).sub
    ((((((((x2).right (h.label 27)).right h.d).right h.d).right h.d).right h.d).right h.d).right h16)).add
    (((((((x2).right (h.label 27)).right h.d).right h.d).right h.d).right h.t).right h17)).sub
    ((((((x2).right (h.label 27)).right h.d).right h.t).right h.t).right h18)).add
    ((((((x3).right (h.label 30)).right (h.label 29)).right h.c).right h.d).right h19)).sub
    ((((((((x3).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.d).right h20)).add
    (((((((x3).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.t).right h21)).sub
    ((((((x3).right (h.label 30)).right (h.label 29)).right h.t).right h.t).right h22)

#print axioms err10g5
#print axioms small10g5

def err10g6 (x : Upper.Raw K) (μ t c s _r : K) :=
  -(x.a*(μ*x.f)*x.z*x.y 27*(μ^3*c)*(μ*x.d)*(10/3))
    +x.a*(μ*x.f)*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(49/9)
    -x.a*(μ*x.f)*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ^2*t)*(49/3)
    +x.a*(μ*x.f)*x.z*x.y 27*(μ^2*t)*(μ^2*t)
    +x.a*(μ^2*s)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(77/12)
    +x.a*(μ^2*s)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ^2*t)*(7/2)
    -x.a*(μ^2*s)*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(22/3)
    -x.a*(μ^2*s)*x.z*x.y 27*(μ*x.d)*(μ^2*t)*(4)
    -(μ*x.f)*(μ*x.f)*x.z*x.y 30*x.y 29*(μ^3*c)*(7/72)
    +(μ*x.f)*(μ*x.f)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(7/27)
    -(μ*x.f)*(μ*x.f)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ^2*t)*(35/72)
    +(μ*x.f)*(μ*x.f)*x.z*x.y 27*(μ^3*c)*(1/9)
    -(μ*x.f)*(μ*x.f)*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(8/27)
    +(μ*x.f)*(μ*x.f)*x.z*x.y 27*(μ*x.d)*(μ^2*t)*(5/9)
    -(μ*x.f)*(μ^2*s)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(7/24)
    -(μ*x.f)*(μ^2*s)*x.z*x.y 30*x.y 29*(μ^2*t)*(7/12)
    +(μ*x.f)*(μ^2*s)*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(1/3)
    +(μ*x.f)*(μ^2*s)*x.z*x.y 27*(μ^2*t)*(2/3)
    -(μ^2*s)*(μ^2*s)*x.z*x.y 30*x.y 29*(μ*x.d)*(7/8)
    +(μ^2*s)*(μ^2*s)*x.z*x.y 27*(μ*x.d)
    +x.a*x.a*x.b*x.z*x.y 30*(μ^3*c)*(μ*x.d)*(μ*x.d)*(1305/2)
    -x.a*x.a*x.b*x.z*x.y 30*(μ^3*c)*(μ^2*t)*(75)
    -x.a*x.a*x.b*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1379)
    +x.a*x.a*x.b*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(2787)

theorem small10g6 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err10g6 x μ t c s r) := by
  have x0 := (((h.a).mul h.f).mul (Radius.z v x)).tiny h.cond.c21 (by ac_rfl)
  have h0 : v (10/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 10 3 (by decide) (by decide)
  have h1 : v (49/9:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 49 9 (by decide) (by decide)
  have h2 : v (49/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 49 3 (by decide) (by decide)
  have x1 := (((h.a).mul h.s).mul (Radius.z v x)).tiny h.cond.c21 (by ac_rfl)
  have h3 : v (77/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 77 12 (by decide) (by decide)
  have h4 : v (7/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 2 (by decide) (by decide)
  have h5 : v (22/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 22 3 (by decide) (by decide)
  have h6 : v 4≤1 := by simpa only [Nat.cast_ofNat] using (h.num 4 (by decide)).le
  have x2 := (((h.f).mul h.f).mul (Radius.z v x)).tiny h.cond.c21 (by ac_rfl)
  have h7 : v (7/72:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 72 (by decide) (by decide)
  have h8 : v (7/27:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 27 (by decide) (by decide)
  have h9 : v (35/72:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 72 (by decide) (by decide)
  have h10 : v (1/9:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 9 (by decide) (by decide)
  have h11 : v (8/27:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 8 27 (by decide) (by decide)
  have h12 : v (5/9:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 9 (by decide) (by decide)
  have x3 := (((h.f).mul h.s).mul (Radius.z v x)).tiny h.cond.c21 (by ac_rfl)
  have h13 : v (7/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 24 (by decide) (by decide)
  have h14 : v (7/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have h15 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 3 (by decide) (by decide)
  have h16 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have x4 := (((h.s).mul h.s).mul (Radius.z v x)).tiny h.cond.c21 (by ac_rfl)
  have h17 : v (7/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  have x5 := ((((h.a).mul h.a).mul h.b).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h18 : v (1305/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 1305 2 (by decide) (by decide)
  have h19 : v 75≤1 := by simpa only [Nat.cast_ofNat] using (h.num 75 (by decide)).le
  have h20 : v 1379≤1 := by simpa only [Nat.cast_ofNat] using (h.num 1379 (by decide)).le
  have h21 : v 2787≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2787 (by decide)).le
  unfold err10g6
  exact ((((((((((((((((((((((((((((x0).right (h.label 27)).right h.c).right h.d).right h0).neg).add
    (((((((x0).right (h.label 27)).right h.d).right h.d).right h.d).right h.d).right h1)).sub
    ((((((x0).right (h.label 27)).right h.d).right h.d).right h.t).right h2)).add
    ((((x0).right (h.label 27)).right h.t).right h.t)).add
    (((((((x1).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h3)).add
    ((((((x1).right (h.label 30)).right (h.label 29)).right h.d).right h.t).right h4)).sub
    ((((((x1).right (h.label 27)).right h.d).right h.d).right h.d).right h5)).sub
    (((((x1).right (h.label 27)).right h.d).right h.t).right h6)).sub
    (((((x2).right (h.label 30)).right (h.label 29)).right h.c).right h7)).add
    (((((((x2).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h8)).sub
    ((((((x2).right (h.label 30)).right (h.label 29)).right h.d).right h.t).right h9)).add
    ((((x2).right (h.label 27)).right h.c).right h10)).sub
    ((((((x2).right (h.label 27)).right h.d).right h.d).right h.d).right h11)).add
    (((((x2).right (h.label 27)).right h.d).right h.t).right h12)).sub
    ((((((x3).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h13)).sub
    (((((x3).right (h.label 30)).right (h.label 29)).right h.t).right h14)).add
    (((((x3).right (h.label 27)).right h.d).right h.d).right h15)).add
    ((((x3).right (h.label 27)).right h.t).right h16)).sub
    (((((x4).right (h.label 30)).right (h.label 29)).right h.d).right h17)).add
    (((x4).right (h.label 27)).right h.d)).add
    ((((((x5).right (h.label 30)).right h.c).right h.d).right h.d).right h18)).sub
    (((((x5).right (h.label 30)).right h.c).right h.t).right h19)).sub
    ((((((((x5).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h.d).right h20)).add
    (((((((x5).right (h.label 30)).right h.d).right h.d).right h.d).right h.t).right h21)

#print axioms err10g6
#print axioms small10g6

def err10g7 (x : Upper.Raw K) (μ t c s r : K) :=
  -(x.a*x.a*x.b*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(μ^2*t)*(444))
    -x.a*x.a*(μ*x.g)*x.z*x.y 30*(μ^3*c)*(μ*x.d)*(47/2)
    +x.a*x.a*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(759/8)
    -x.a*x.a*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*(465/4)
    +x.a*x.a*(μ*x.g)*x.z*x.y 30*(μ^2*t)*(μ^2*t)*(45/8)
    -x.a*x.a*(μ^2*r)*x.z*x.y 30*(μ^3*c)*(25/4)
    +x.a*x.a*(μ^2*r)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(209/2)
    -x.a*x.a*(μ^2*r)*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(141/2)
    -x.a*x.b*(μ*x.f)*x.z*x.y 30*(μ^3*c)*(μ*x.d)*(77/2)
    +x.a*x.b*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1639/12)
    -x.a*x.b*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*(167)
    +x.a*x.b*(μ*x.f)*x.z*x.y 30*(μ^2*t)*(μ^2*t)*(41/4)
    -x.a*x.b*(μ^2*s)*x.z*x.y 30*(μ^3*c)*(25/2)
    +x.a*x.b*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(259/2)
    -x.a*x.b*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(171/2)
    +x.a*(μ*x.e)*x.z*x.y 30*(μ^3*c)*(μ*x.d)*(13/4)
    -x.a*(μ*x.e)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(41/16)
    +x.a*(μ*x.e)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*(99/8)
    -x.a*(μ*x.e)*x.z*x.y 30*(μ^2*t)*(μ^2*t)*(27/16)
    +x.a*(μ*x.f)*(μ*x.g)*x.z*x.y 30*(μ^3*c)
    -x.a*(μ*x.f)*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(101/12)
    +x.a*(μ*x.f)*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(21/4)
    -x.a*(μ*x.f)*(μ^2*r)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(10)
    +x.a*(μ*x.f)*(μ^2*r)*x.z*x.y 30*(μ^2*t)*(3)

theorem small10g7 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err10g7 x μ t c s r) := by
  have x0 := ((((h.a).mul h.a).mul h.b).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h0 : v 444≤1 := by simpa only [Nat.cast_ofNat] using (h.num 444 (by decide)).le
  have x1 := ((((h.a).mul h.a).mul h.g).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h1 : v (47/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 47 2 (by decide) (by decide)
  have h2 : v (759/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 759 8 (by decide) (by decide)
  have h3 : v (465/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 465 4 (by decide) (by decide)
  have h4 : v (45/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 45 8 (by decide) (by decide)
  have x2 := ((((h.a).mul h.a).mul h.r).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h5 : v (25/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 25 4 (by decide) (by decide)
  have h6 : v (209/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 209 2 (by decide) (by decide)
  have h7 : v (141/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 141 2 (by decide) (by decide)
  have x3 := ((((h.a).mul h.b).mul h.f).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h8 : v (77/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 77 2 (by decide) (by decide)
  have h9 : v (1639/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 1639 12 (by decide) (by decide)
  have h10 : v 167≤1 := by simpa only [Nat.cast_ofNat] using (h.num 167 (by decide)).le
  have h11 : v (41/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 41 4 (by decide) (by decide)
  have x4 := ((((h.a).mul h.b).mul h.s).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h12 : v (25/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 25 2 (by decide) (by decide)
  have h13 : v (259/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 259 2 (by decide) (by decide)
  have h14 : v (171/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 171 2 (by decide) (by decide)
  have x5 := (((h.a).mul h.e).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h15 : v (13/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 13 4 (by decide) (by decide)
  have h16 : v (41/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 41 16 (by decide) (by decide)
  have h17 : v (99/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 99 8 (by decide) (by decide)
  have h18 : v (27/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 27 16 (by decide) (by decide)
  have x6 := ((((h.a).mul h.f).mul h.g).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h19 : v (101/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 101 12 (by decide) (by decide)
  have h20 : v (21/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 4 (by decide) (by decide)
  have x7 := ((((h.a).mul h.f).mul h.r).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h21 : v 10≤1 := by simpa only [Nat.cast_ofNat] using (h.num 10 (by decide)).le
  have h22 : v 3≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3 (by decide)).le
  unfold err10g7
  exact (((((((((((((((((((((((((((((x0).right (h.label 30)).right h.d).right h.t).right h.t).right h0).neg).sub
    (((((x1).right (h.label 30)).right h.c).right h.d).right h1)).add
    (((((((x1).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h2)).sub
    ((((((x1).right (h.label 30)).right h.d).right h.d).right h.t).right h3)).add
    (((((x1).right (h.label 30)).right h.t).right h.t).right h4)).sub
    ((((x2).right (h.label 30)).right h.c).right h5)).add
    ((((((x2).right (h.label 30)).right h.d).right h.d).right h.d).right h6)).sub
    (((((x2).right (h.label 30)).right h.d).right h.t).right h7)).sub
    (((((x3).right (h.label 30)).right h.c).right h.d).right h8)).add
    (((((((x3).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h9)).sub
    ((((((x3).right (h.label 30)).right h.d).right h.d).right h.t).right h10)).add
    (((((x3).right (h.label 30)).right h.t).right h.t).right h11)).sub
    ((((x4).right (h.label 30)).right h.c).right h12)).add
    ((((((x4).right (h.label 30)).right h.d).right h.d).right h.d).right h13)).sub
    (((((x4).right (h.label 30)).right h.d).right h.t).right h14)).add
    (((((x5).right (h.label 30)).right h.c).right h.d).right h15)).sub
    (((((((x5).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h16)).add
    ((((((x5).right (h.label 30)).right h.d).right h.d).right h.t).right h17)).sub
    (((((x5).right (h.label 30)).right h.t).right h.t).right h18)).add
    (((x6).right (h.label 30)).right h.c)).sub
    ((((((x6).right (h.label 30)).right h.d).right h.d).right h.d).right h19)).add
    (((((x6).right (h.label 30)).right h.d).right h.t).right h20)).sub
    (((((x7).right (h.label 30)).right h.d).right h.d).right h21)).add
    ((((x7).right (h.label 30)).right h.t).right h22)

#print axioms err10g7
#print axioms small10g7

def err10g8 (x : Upper.Raw K) (μ t c s r : K) :=
  -(x.a*(μ*x.g)*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(33/4))
    +x.a*(μ*x.g)*(μ^2*s)*x.z*x.y 30*(μ^2*t)*(9/4)
    -x.a*(μ^2*r)*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(13/2)
    +x.b*(μ*x.f)*(μ*x.f)*x.z*x.y 30*(μ^3*c)*(3/8)
    -x.b*(μ*x.f)*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(11/4)
    +x.b*(μ*x.f)*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(3/2)
    -x.b*(μ*x.f)*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(6)
    +x.b*(μ*x.f)*(μ^2*s)*x.z*x.y 30*(μ^2*t)*(3/2)
    -x.b*(μ^2*s)*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(5/4)
    -(μ*x.e)*(μ*x.f)*x.z*x.y 30*(μ^3*c)*(1/6)
    +(μ*x.e)*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(5/24)
    -(μ*x.e)*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(1/2)
    +(μ*x.e)*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(3/8)
    -(μ*x.e)*(μ^2*s)*x.z*x.y 30*(μ^2*t)*(1/4)
    +(μ*x.f)*(μ*x.f)*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(1/8)
    +(μ*x.f)*(μ*x.f)*(μ^2*r)*x.z*x.y 30*(μ*x.d)*(5/24)
    +(μ*x.f)*(μ*x.g)*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(1/3)
    +(μ*x.f)*(μ^2*r)*(μ^2*s)*x.z*x.y 30*(1/3)
    +(μ*x.g)*(μ^2*s)*(μ^2*s)*x.z*x.y 30*(1/12)
    +x.a*x.a*x.a*x.b*(μ^3*c)*(μ*x.d)*(μ*x.d)*(2880)
    -x.a*x.a*x.a*x.b*(μ^3*c)*(μ^2*t)*(200)
    -x.a*x.a*x.a*x.b*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(11668)
    +x.a*x.a*x.a*x.b*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(11424)
    -x.a*x.a*x.a*x.b*(μ*x.d)*(μ^2*t)*(μ^2*t)*(708)

theorem small10g8 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err10g8 x μ t c s r) := by
  have x0 := ((((h.a).mul h.g).mul h.s).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h0 : v (33/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 33 4 (by decide) (by decide)
  have h1 : v (9/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 9 4 (by decide) (by decide)
  have x1 := ((((h.a).mul h.r).mul h.s).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h2 : v (13/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 13 2 (by decide) (by decide)
  have x2 := ((((h.b).mul h.f).mul h.f).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h3 : v (3/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 8 (by decide) (by decide)
  have h4 : v (11/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 11 4 (by decide) (by decide)
  have h5 : v (3/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have x3 := ((((h.b).mul h.f).mul h.s).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h6 : v 6≤1 := by simpa only [Nat.cast_ofNat] using (h.num 6 (by decide)).le
  have x4 := ((((h.b).mul h.s).mul h.s).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h7 : v (5/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have x5 := (((h.e).mul h.f).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h8 : v (1/6:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 6 (by decide) (by decide)
  have h9 : v (5/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 24 (by decide) (by decide)
  have h10 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 2 (by decide) (by decide)
  have x6 := (((h.e).mul h.s).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h11 : v (1/4:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 4 (by decide) (by decide)
  have x7 := ((((h.f).mul h.f).mul h.g).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h12 : v (1/8:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 8 (by decide) (by decide)
  have x8 := ((((h.f).mul h.f).mul h.r).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have x9 := ((((h.f).mul h.g).mul h.s).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h13 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 3 (by decide) (by decide)
  have x10 := ((((h.f).mul h.r).mul h.s).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have x11 := ((((h.g).mul h.s).mul h.s).mul (Radius.z v x)).tiny h.cond.c211 (by ac_rfl)
  have h14 : v (1/12:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 12 (by decide) (by decide)
  have x12 := ((((h.a).mul h.a).mul h.a).mul h.b).tiny h.cond.c31 (by ac_rfl)
  have h15 : v 2880≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2880 (by decide)).le
  have h16 : v 200≤1 := by simpa only [Nat.cast_ofNat] using (h.num 200 (by decide)).le
  have h17 : v 11668≤1 := by simpa only [Nat.cast_ofNat] using (h.num 11668 (by decide)).le
  have h18 : v 11424≤1 := by simpa only [Nat.cast_ofNat] using (h.num 11424 (by decide)).le
  have h19 : v 708≤1 := by simpa only [Nat.cast_ofNat] using (h.num 708 (by decide)).le
  unfold err10g8
  exact ((((((((((((((((((((((((((((x0).right (h.label 30)).right h.d).right h.d).right h0).neg).add
    ((((x0).right (h.label 30)).right h.t).right h1)).sub
    ((((x1).right (h.label 30)).right h.d).right h2)).add
    ((((x2).right (h.label 30)).right h.c).right h3)).sub
    ((((((x2).right (h.label 30)).right h.d).right h.d).right h.d).right h4)).add
    (((((x2).right (h.label 30)).right h.d).right h.t).right h5)).sub
    (((((x3).right (h.label 30)).right h.d).right h.d).right h6)).add
    ((((x3).right (h.label 30)).right h.t).right h5)).sub
    ((((x4).right (h.label 30)).right h.d).right h7)).sub
    ((((x5).right (h.label 30)).right h.c).right h8)).add
    ((((((x5).right (h.label 30)).right h.d).right h.d).right h.d).right h9)).sub
    (((((x5).right (h.label 30)).right h.d).right h.t).right h10)).add
    (((((x6).right (h.label 30)).right h.d).right h.d).right h3)).sub
    ((((x6).right (h.label 30)).right h.t).right h11)).add
    (((((x7).right (h.label 30)).right h.d).right h.d).right h12)).add
    ((((x8).right (h.label 30)).right h.d).right h9)).add
    ((((x9).right (h.label 30)).right h.d).right h13)).add
    (((x10).right (h.label 30)).right h13)).add
    (((x11).right (h.label 30)).right h14)).add
    (((((x12).right h.c).right h.d).right h.d).right h15)).sub
    ((((x12).right h.c).right h.t).right h16)).sub
    (((((((x12).right h.d).right h.d).right h.d).right h.d).right h.d).right h17)).add
    ((((((x12).right h.d).right h.d).right h.d).right h.t).right h18)).sub
    (((((x12).right h.d).right h.t).right h.t).right h19)

#print axioms err10g8
#print axioms small10g8

def err10g9 (x : Upper.Raw K) (μ t c s r : K) :=
  -(x.a*x.a*x.a*(μ*x.g)*(μ^3*c)*(μ*x.d)*(146/3))
    +x.a*x.a*x.a*(μ*x.g)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1420/3)
    -x.a*x.a*x.a*(μ*x.g)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(134)
    -x.a*x.a*x.a*(μ*x.g)*(μ^2*t)*(μ^2*t)*(18)
    -x.a*x.a*x.a*(μ^2*r)*(μ^3*c)*(20/3)
    +x.a*x.a*x.a*(μ^2*r)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1702/3)
    -x.a*x.a*x.a*(μ^2*r)*(μ*x.d)*(μ^2*t)*(146)
    -x.a*x.a*x.b*(μ*x.f)*(μ^3*c)*(μ*x.d)*(342)
    +x.a*x.a*x.b*(μ*x.f)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(5632/3)
    -x.a*x.a*x.b*(μ*x.f)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(1366)
    +x.a*x.a*x.b*(μ*x.f)*(μ^2*t)*(μ^2*t)*(66)
    -x.a*x.a*x.b*(μ^2*s)*(μ^3*c)*(20)
    +x.a*x.a*x.b*(μ^2*s)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(594)
    -x.a*x.a*x.b*(μ^2*s)*(μ*x.d)*(μ^2*t)*(306)
    +x.a*x.a*(μ*x.e)*(μ^3*c)*(μ*x.d)*(24)
    -x.a*x.a*(μ*x.e)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(65/2)
    +x.a*x.a*(μ*x.e)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(54)
    +x.a*x.a*(μ*x.e)*(μ^2*t)*(μ^2*t)*(9/2)
    +x.a*x.a*(μ*x.f)*(μ*x.g)*(μ^3*c)*(4)
    -x.a*x.a*(μ*x.f)*(μ*x.g)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(50)
    +x.a*x.a*(μ*x.f)*(μ*x.g)*(μ*x.d)*(μ^2*t)*(6)
    -x.a*x.a*(μ*x.f)*(μ^2*r)*(μ*x.d)*(μ*x.d)*(78)
    +x.a*x.a*(μ*x.f)*(μ^2*r)*(μ^2*t)*(12)
    -x.a*x.a*(μ*x.g)*(μ^2*s)*(μ*x.d)*(μ*x.d)*(36)

theorem small10g9 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err10g9 x μ t c s r) := by
  have x0 := ((((h.a).mul h.a).mul h.a).mul h.g).tiny h.cond.c31 (by ac_rfl)
  have h0 : v (146/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 146 3 (by decide) (by decide)
  have h1 : v (1420/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 1420 3 (by decide) (by decide)
  have h2 : v 134≤1 := by simpa only [Nat.cast_ofNat] using (h.num 134 (by decide)).le
  have h3 : v 18≤1 := by simpa only [Nat.cast_ofNat] using (h.num 18 (by decide)).le
  have x1 := ((((h.a).mul h.a).mul h.a).mul h.r).tiny h.cond.c31 (by ac_rfl)
  have h4 : v (20/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 20 3 (by decide) (by decide)
  have h5 : v (1702/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 1702 3 (by decide) (by decide)
  have h6 : v 146≤1 := by simpa only [Nat.cast_ofNat] using (h.num 146 (by decide)).le
  have x2 := ((((h.a).mul h.a).mul h.b).mul h.f).tiny h.cond.c31 (by ac_rfl)
  have h7 : v 342≤1 := by simpa only [Nat.cast_ofNat] using (h.num 342 (by decide)).le
  have h8 : v (5632/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5632 3 (by decide) (by decide)
  have h9 : v 1366≤1 := by simpa only [Nat.cast_ofNat] using (h.num 1366 (by decide)).le
  have h10 : v 66≤1 := by simpa only [Nat.cast_ofNat] using (h.num 66 (by decide)).le
  have x3 := ((((h.a).mul h.a).mul h.b).mul h.s).tiny h.cond.c31 (by ac_rfl)
  have h11 : v 20≤1 := by simpa only [Nat.cast_ofNat] using (h.num 20 (by decide)).le
  have h12 : v 594≤1 := by simpa only [Nat.cast_ofNat] using (h.num 594 (by decide)).le
  have h13 : v 306≤1 := by simpa only [Nat.cast_ofNat] using (h.num 306 (by decide)).le
  have x4 := (((h.a).mul h.a).mul h.e).tiny h.cond.c31 (by ac_rfl)
  have h14 : v 24≤1 := by simpa only [Nat.cast_ofNat] using (h.num 24 (by decide)).le
  have h15 : v (65/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 65 2 (by decide) (by decide)
  have h16 : v 54≤1 := by simpa only [Nat.cast_ofNat] using (h.num 54 (by decide)).le
  have h17 : v (9/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 9 2 (by decide) (by decide)
  have x5 := ((((h.a).mul h.a).mul h.f).mul h.g).tiny h.cond.c31 (by ac_rfl)
  have h18 : v 4≤1 := by simpa only [Nat.cast_ofNat] using (h.num 4 (by decide)).le
  have h19 : v 50≤1 := by simpa only [Nat.cast_ofNat] using (h.num 50 (by decide)).le
  have h20 : v 6≤1 := by simpa only [Nat.cast_ofNat] using (h.num 6 (by decide)).le
  have x6 := ((((h.a).mul h.a).mul h.f).mul h.r).tiny h.cond.c31 (by ac_rfl)
  have h21 : v 78≤1 := by simpa only [Nat.cast_ofNat] using (h.num 78 (by decide)).le
  have h22 : v 12≤1 := by simpa only [Nat.cast_ofNat] using (h.num 12 (by decide)).le
  have x7 := ((((h.a).mul h.a).mul h.g).mul h.s).tiny h.cond.c31 (by ac_rfl)
  have h23 : v 36≤1 := by simpa only [Nat.cast_ofNat] using (h.num 36 (by decide)).le
  unfold err10g9
  exact (((((((((((((((((((((((((((x0).right h.c).right h.d).right h0).neg).add
    ((((((x0).right h.d).right h.d).right h.d).right h.d).right h1)).sub
    (((((x0).right h.d).right h.d).right h.t).right h2)).sub
    ((((x0).right h.t).right h.t).right h3)).sub
    (((x1).right h.c).right h4)).add
    (((((x1).right h.d).right h.d).right h.d).right h5)).sub
    ((((x1).right h.d).right h.t).right h6)).sub
    ((((x2).right h.c).right h.d).right h7)).add
    ((((((x2).right h.d).right h.d).right h.d).right h.d).right h8)).sub
    (((((x2).right h.d).right h.d).right h.t).right h9)).add
    ((((x2).right h.t).right h.t).right h10)).sub
    (((x3).right h.c).right h11)).add
    (((((x3).right h.d).right h.d).right h.d).right h12)).sub
    ((((x3).right h.d).right h.t).right h13)).add
    ((((x4).right h.c).right h.d).right h14)).sub
    ((((((x4).right h.d).right h.d).right h.d).right h.d).right h15)).add
    (((((x4).right h.d).right h.d).right h.t).right h16)).add
    ((((x4).right h.t).right h.t).right h17)).add
    (((x5).right h.c).right h18)).sub
    (((((x5).right h.d).right h.d).right h.d).right h19)).add
    ((((x5).right h.d).right h.t).right h20)).sub
    ((((x6).right h.d).right h.d).right h21)).add
    (((x6).right h.t).right h22)).sub
    ((((x7).right h.d).right h.d).right h23)

#print axioms err10g9
#print axioms small10g9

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
def err10g10 (x : Upper.Raw K) (μ t c s r : K) :=
  -(x.a*x.a*(μ*x.g)*(μ^2*s)*(μ^2*t)*(6))
    -x.a*x.a*(μ^2*r)*(μ^2*s)*(μ*x.d)*(48)
    +x.a*x.b*(μ*x.f)*(μ*x.f)*(μ^3*c)*(28/3)
    -x.a*x.b*(μ*x.f)*(μ*x.f)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(650/9)
    +x.a*x.b*(μ*x.f)*(μ*x.f)*(μ*x.d)*(μ^2*t)*(74/3)
    -x.a*x.b*(μ*x.f)*(μ^2*s)*(μ*x.d)*(μ*x.d)*(62)
    +x.a*x.b*(μ*x.f)*(μ^2*s)*(μ^2*t)*(38)
    +x.a*x.b*(μ^2*s)*(μ^2*s)*(μ*x.d)*(60)
    -x.a*(μ*x.e)*(μ*x.f)*(μ^3*c)*(2)
    +x.a*(μ*x.e)*(μ*x.f)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(14/3)
    -x.a*(μ*x.e)*(μ*x.f)*(μ*x.d)*(μ^2*t)*(3)
    -x.a*(μ*x.e)*(μ^2*s)*(μ*x.d)*(μ*x.d)*(12)
    +x.a*(μ*x.e)*(μ^2*s)*(μ^2*t)*(3)
    -x.a*(μ*x.f)*(μ*x.f)*(μ*x.g)*(μ*x.d)*(μ*x.d)
    +x.a*(μ*x.f)*(μ*x.f)*(μ*x.g)*(μ^2*t)*(2/3)
    +x.a*(μ*x.f)*(μ*x.f)*(μ^2*r)*(μ*x.d)*(2)
    +x.a*(μ*x.f)*(μ*x.g)*(μ^2*s)*(μ*x.d)*(2)
    +x.a*(μ*x.f)*(μ^2*r)*(μ^2*s)*(4)
    -x.a*(μ*x.g)*(μ^2*s)*(μ^2*s)
    -x.b*(μ*x.f)*(μ*x.f)*(μ*x.f)*(μ*x.d)*(μ*x.d)*(1/9)
    +x.b*(μ*x.f)*(μ*x.f)*(μ*x.f)*(μ^2*t)*(4/9)
    -x.b*(μ*x.f)*(μ^2*s)*(μ^2*s)
    -(μ*x.e)*(μ*x.f)*(μ*x.f)*(μ*x.d)*(μ*x.d)*(1/6)
    -(μ*x.e)*(μ*x.f)*(μ*x.f)*(μ^2*t)*(1/6)

theorem small10g10 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err10g10 x μ t c s r) := by
  have x0 := ((((h.a).mul h.a).mul h.g).mul h.s).tiny h.cond.c31 (by ac_rfl)
  have h0 : v 6≤1 := by simpa only [Nat.cast_ofNat] using (h.num 6 (by decide)).le
  have x1 := ((((h.a).mul h.a).mul h.r).mul h.s).tiny h.cond.c31 (by ac_rfl)
  have h1 : v 48≤1 := by simpa only [Nat.cast_ofNat] using (h.num 48 (by decide)).le
  have x2 := ((((h.a).mul h.b).mul h.f).mul h.f).tiny h.cond.c31 (by ac_rfl)
  have h2 : v (28/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 28 3 (by decide) (by decide)
  have h3 : v (650/9:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 650 9 (by decide) (by decide)
  have h4 : v (74/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 74 3 (by decide) (by decide)
  have x3 := ((((h.a).mul h.b).mul h.f).mul h.s).tiny h.cond.c31 (by ac_rfl)
  have h5 : v 62≤1 := by simpa only [Nat.cast_ofNat] using (h.num 62 (by decide)).le
  have h6 : v 38≤1 := by simpa only [Nat.cast_ofNat] using (h.num 38 (by decide)).le
  have x4 := ((((h.a).mul h.b).mul h.s).mul h.s).tiny h.cond.c31 (by ac_rfl)
  have h7 : v 60≤1 := by simpa only [Nat.cast_ofNat] using (h.num 60 (by decide)).le
  have x5 := (((h.a).mul h.e).mul h.f).tiny h.cond.c31 (by ac_rfl)
  have h8 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have h9 : v (14/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 14 3 (by decide) (by decide)
  have h10 : v 3≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3 (by decide)).le
  have x6 := (((h.a).mul h.e).mul h.s).tiny h.cond.c31 (by ac_rfl)
  have h11 : v 12≤1 := by simpa only [Nat.cast_ofNat] using (h.num 12 (by decide)).le
  have x7 := ((((h.a).mul h.f).mul h.f).mul h.g).tiny h.cond.c31 (by ac_rfl)
  have h12 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have x8 := ((((h.a).mul h.f).mul h.f).mul h.r).tiny h.cond.c31 (by ac_rfl)
  have x9 := ((((h.a).mul h.f).mul h.g).mul h.s).tiny h.cond.c31 (by ac_rfl)
  have x10 := ((((h.a).mul h.f).mul h.r).mul h.s).tiny h.cond.c31 (by ac_rfl)
  have h13 : v 4≤1 := by simpa only [Nat.cast_ofNat] using (h.num 4 (by decide)).le
  have x11 := ((((h.a).mul h.g).mul h.s).mul h.s).tiny h.cond.c31 (by ac_rfl)
  have x12 := ((((h.b).mul h.f).mul h.f).mul h.f).tiny h.cond.c31 (by ac_rfl)
  have h14 : v (1/9:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 9 (by decide) (by decide)
  have h15 : v (4/9:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 4 9 (by decide) (by decide)
  have x13 := ((((h.b).mul h.f).mul h.s).mul h.s).tiny h.cond.c31 (by ac_rfl)
  have x14 := (((h.e).mul h.f).mul h.f).tiny h.cond.c31 (by ac_rfl)
  have h16 : v (1/6:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 6 (by decide) (by decide)
  unfold err10g10
  exact ((((((((((((((((((((((((((x0).right h.t).right h0).neg).sub
    (((x1).right h.d).right h1)).add
    (((x2).right h.c).right h2)).sub
    (((((x2).right h.d).right h.d).right h.d).right h3)).add
    ((((x2).right h.d).right h.t).right h4)).sub
    ((((x3).right h.d).right h.d).right h5)).add
    (((x3).right h.t).right h6)).add
    (((x4).right h.d).right h7)).sub
    (((x5).right h.c).right h8)).add
    (((((x5).right h.d).right h.d).right h.d).right h9)).sub
    ((((x5).right h.d).right h.t).right h10)).sub
    ((((x6).right h.d).right h.d).right h11)).add
    (((x6).right h.t).right h10)).sub
    (((x7).right h.d).right h.d)).add
    (((x7).right h.t).right h12)).add
    (((x8).right h.d).right h8)).add
    (((x9).right h.d).right h8)).add
    ((x10).right h13)).sub
    (x11)).sub
    ((((x12).right h.d).right h.d).right h14)).add
    (((x12).right h.t).right h15)).sub
    (x13)).sub
    ((((x14).right h.d).right h.d).right h16)).sub
    (((x14).right h.t).right h16)

#print axioms err10g10
#print axioms small10g10

def err10g11 (x : Upper.Raw K) (μ _t _c s r : K) :=
  (μ*x.e)*(μ*x.f)*(μ^2*s)*(μ*x.d)
    +(μ*x.e)*(μ^2*s)*(μ^2*s)*(3/2)
    +(μ*x.f)*(μ*x.f)*(μ*x.f)*(μ*x.g)*(μ*x.d)*(4/27)
    +(μ*x.f)*(μ*x.f)*(μ*x.f)*(μ^2*r)*(1/27)
    +(μ*x.f)*(μ*x.f)*(μ*x.g)*(μ^2*s)*(1/9)

theorem small10g11 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err10g11 x μ t c s r) := by
  have x0 := (((h.e).mul h.f).mul h.s).tiny h.cond.c31 (by ac_rfl)
  have x1 := (((h.e).mul h.s).mul h.s).tiny h.cond.c31 (by ac_rfl)
  have h0 : v (3/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have x2 := ((((h.f).mul h.f).mul h.f).mul h.g).tiny h.cond.c31 (by ac_rfl)
  have h1 : v (4/27:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 4 27 (by decide) (by decide)
  have x3 := ((((h.f).mul h.f).mul h.f).mul h.r).tiny h.cond.c31 (by ac_rfl)
  have h2 : v (1/27:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 27 (by decide) (by decide)
  have x4 := ((((h.f).mul h.f).mul h.g).mul h.s).tiny h.cond.c31 (by ac_rfl)
  have h3 : v (1/9:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 9 (by decide) (by decide)
  unfold err10g11
  exact (((((x0).right h.d).add
    ((x1).right h0)).add
    (((x2).right h.d).right h1)).add
    ((x3).right h2)).add
    ((x4).right h3)

#print axioms err10g11
#print axioms small10g11

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
