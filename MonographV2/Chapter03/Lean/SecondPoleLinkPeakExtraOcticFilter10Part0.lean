import SecondPoleLinkPeakExtraOcticNarrow

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}
variable {A B : Γ}
def err10g0 (x : Upper.Raw K) (μ t c _s r : K) :=
  -(x.b*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ^3*c)*(μ*x.d)*(μ*x.d)*(315/128))
    +x.b*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ^3*c)*(μ^2*t)*(35/64)
    +x.b*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(37/32)
    -x.b*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(495/64)
    +x.b*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*(μ^2*t)*(105/64)
    +(μ*x.g)*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ^3*c)*(μ*x.d)*(35/192)
    -(μ*x.g)*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(49/512)
    +(μ*x.g)*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*(141/256)
    +(μ*x.g)*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ^2*t)*(μ^2*t)*(1/512)
    +(μ^2*r)*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ^3*c)*(137/768)
    -(μ^2*r)*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(19/192)
    +(μ^2*r)*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*(35/64)
    -x.z*x.y 30*x.y 30*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)*(μ*x.d)*x.z*x.z*(203/256)
    +x.z*x.y 30*x.y 30*x.y 30*x.y 29*(μ^3*c)*(μ^2*t)*x.z*x.z*(203/512)
    -x.z*x.y 30*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(217/1024)
    -x.z*x.y 30*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*x.z*x.z*(287/256)
    +x.z*x.y 30*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ^2*t)*(μ^2*t)*x.z*x.z*(63/1024)
    +x.z*x.y 30*x.y 30*x.y 27*(μ^3*c)*(μ*x.d)*(μ*x.d)*x.z*x.z*(27/32)
    -x.z*x.y 30*x.y 30*x.y 27*(μ^3*c)*(μ^2*t)*x.z*x.z*(27/64)
    +x.z*x.y 30*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(29/128)
    +x.z*x.y 30*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*x.z*x.z*(37/32)
    -x.z*x.y 30*x.y 30*x.y 27*(μ*x.d)*(μ^2*t)*(μ^2*t)*x.z*x.z*(3/128)
    +x.z*x.y 30*x.y 29*x.y 28*(μ^3*c)*(μ*x.d)*(μ*x.d)*(21/16)
    -x.z*x.y 30*x.y 29*x.y 28*(μ^3*c)*(μ^2*t)*(21/32)

theorem small10g0 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err10g0 x μ t c s r) := by
  have x0 := ((((h.b).mul (Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.c03 (by ac_rfl)
  have h0 : v (315/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 315 128 (by decide) (by decide)
  have h1 : v (35/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 64 (by decide) (by decide)
  have h2 : v (37/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 37 32 (by decide) (by decide)
  have h3 : v (495/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 495 64 (by decide) (by decide)
  have h4 : v (105/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 105 64 (by decide) (by decide)
  have x1 := ((((h.g).mul (Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.c03 (by ac_rfl)
  have h5 : v (35/192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 192 (by decide) (by decide)
  have h6 : v (49/512:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 49 512 (by decide) (by decide)
  have h7 : v (141/256:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 141 256 (by decide) (by decide)
  have h8 : v (1/512:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 512 (by decide) (by decide)
  have x2 := ((((h.r).mul (Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.c03 (by ac_rfl)
  have h9 : v (137/768:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 137 768 (by decide) (by decide)
  have h10 : v (19/192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 19 192 (by decide) (by decide)
  have x3 := ((Radius.z v x)).tiny h.cond.c1 (by ac_rfl)
  have h11 : v (203/256:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 203 256 (by decide) (by decide)
  have h12 : v (203/512:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 203 512 (by decide) (by decide)
  have h13 : v (217/1024:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 217 1024 (by decide) (by decide)
  have h14 : v (287/256:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 287 256 (by decide) (by decide)
  have h15 : v (63/1024:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 63 1024 (by decide) (by decide)
  have h16 : v (27/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 27 32 (by decide) (by decide)
  have h17 : v (27/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 27 64 (by decide) (by decide)
  have h18 : v (29/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 29 128 (by decide) (by decide)
  have h19 : v (3/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 128 (by decide) (by decide)
  have h20 : v (21/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 16 (by decide) (by decide)
  have h21 : v (21/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  unfold err10g0
  exact (((((((((((((((((((((((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.c).right h.d).right h.d).right h0).neg).add
    (((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.c).right h.t).right h1)).add
    ((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h.d).right h2)).sub
    (((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.t).right h3)).add
    ((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.d).right h.t).right h.t).right h4)).add
    (((((((x1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.c).right h.d).right h5)).sub
    (((((((((x1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h6)).add
    ((((((((x1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.t).right h7)).add
    (((((((x1).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.t).right h.t).right h8)).add
    ((((((x2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.c).right h9)).sub
    ((((((((x2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h10)).add
    (((((((x2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.d).right h.t).right h1)).sub
    (((((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.c).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h11)).add
    ((((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.c).right h.t).right h.cond.label.le).right h.cond.label.le).right h12)).sub
    (((((((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h13)).sub
    ((((((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h14)).add
    (((((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.t).right h.t).right h.cond.label.le).right h.cond.label.le).right h15)).add
    ((((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.c).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h16)).sub
    (((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.c).right h.t).right h.cond.label.le).right h.cond.label.le).right h17)).add
    ((((((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h18)).add
    (((((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h2)).sub
    ((((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.d).right h.t).right h.t).right h.cond.label.le).right h.cond.label.le).right h19)).add
    ((((((((x3).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.c).right h.d).right h.d).right h20)).sub
    (((((((x3).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.c).right h.t).right h21)

#print axioms err10g0
#print axioms small10g0

def err10g1 (x : Upper.Raw K) (μ t c _s _r : K) :=
  x.z*x.y 30*x.y 29*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(21/64)
    +x.z*x.y 30*x.y 29*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(7/6)
    +x.z*x.y 30*x.y 29*x.y 28*(μ*x.d)*(μ^2*t)*(μ^2*t)*(49/64)
    -x.z*x.y 30*x.y 25*(μ^3*c)*(μ*x.d)*(μ*x.d)*(3/2)
    +x.z*x.y 30*x.y 25*(μ^3*c)*(μ^2*t)*(3/4)
    -x.z*x.y 30*x.y 25*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(3/8)
    -x.z*x.y 30*x.y 25*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(3)
    +x.z*x.y 30*x.y 25*(μ*x.d)*(μ^2*t)*(μ^2*t)*(9/8)
    -x.z*x.y 29*x.y 26*(μ^3*c)*(μ*x.d)*(μ*x.d)*(3/2)
    +x.z*x.y 29*x.y 26*(μ^3*c)*(μ^2*t)*(3/4)
    -x.z*x.y 29*x.y 26*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(3/8)
    -x.z*x.y 29*x.y 26*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(3)
    +x.z*x.y 29*x.y 26*(μ*x.d)*(μ^2*t)*(μ^2*t)*(9/8)
    +x.z*x.y 28*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(5/3)
    -x.z*x.y 28*x.y 27*(μ*x.d)*(μ^2*t)*(μ^2*t)*(2)
    +x.z*x.y 23*(μ^3*c)*(μ*x.d)*(μ*x.d)*(2)
    -x.z*x.y 23*(μ^3*c)*(μ^2*t)
    +x.z*x.y 23*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/2)
    +x.z*x.y 23*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(4)
    -x.z*x.y 23*(μ*x.d)*(μ^2*t)*(μ^2*t)*(3/2)
    -x.a*x.b*x.y 30*x.y 30*(μ^3*c)*(μ*x.d)*(μ*x.d)*x.z*x.z*(1575/8)
    +x.a*x.b*x.y 30*x.y 30*(μ^3*c)*(μ^2*t)*x.z*x.z*(225/8)
    +x.a*x.b*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(5727/16)
    -x.a*x.b*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*x.z*x.z*(867)

theorem small10g1 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err10g1 x μ t c s r) := by
  have x0 := ((Radius.z v x)).tiny h.cond.c1 (by ac_rfl)
  have h0 : v (21/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 64 (by decide) (by decide)
  have h1 : v (7/6:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 6 (by decide) (by decide)
  have h2 : v (49/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 49 64 (by decide) (by decide)
  have h3 : v (3/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have h4 : v (3/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have h5 : v (3/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 8 (by decide) (by decide)
  have h6 : v 3≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3 (by decide)).le
  have h7 : v (9/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 9 8 (by decide) (by decide)
  have h8 : v (5/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 3 (by decide) (by decide)
  have h9 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have h10 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 2 (by decide) (by decide)
  have h11 : v 4≤1 := by simpa only [Nat.cast_ofNat] using (h.num 4 (by decide)).le
  have x1 := ((h.a).mul h.b).tiny h.cond.c11 (by ac_rfl)
  have h12 : v (1575/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 1575 8 (by decide) (by decide)
  have h13 : v (225/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 225 8 (by decide) (by decide)
  have h14 : v (5727/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5727 16 (by decide) (by decide)
  have h15 : v 867≤1 := by simpa only [Nat.cast_ofNat] using (h.num 867 (by decide)).le
  unfold err10g1
  exact ((((((((((((((((((((((((((((((((x0).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.d).right h.d).right h.d).right h.d).right h.d).right h0).add
    (((((((((x0).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.d).right h.d).right h.d).right h.t).right h1)).add
    ((((((((x0).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.d).right h.t).right h.t).right h2)).sub
    (((((((x0).right (h.label 30)).right (h.label 25)).right h.c).right h.d).right h.d).right h3)).add
    ((((((x0).right (h.label 30)).right (h.label 25)).right h.c).right h.t).right h4)).sub
    (((((((((x0).right (h.label 30)).right (h.label 25)).right h.d).right h.d).right h.d).right h.d).right h.d).right h5)).sub
    ((((((((x0).right (h.label 30)).right (h.label 25)).right h.d).right h.d).right h.d).right h.t).right h6)).add
    (((((((x0).right (h.label 30)).right (h.label 25)).right h.d).right h.t).right h.t).right h7)).sub
    (((((((x0).right (h.label 29)).right (h.label 26)).right h.c).right h.d).right h.d).right h3)).add
    ((((((x0).right (h.label 29)).right (h.label 26)).right h.c).right h.t).right h4)).sub
    (((((((((x0).right (h.label 29)).right (h.label 26)).right h.d).right h.d).right h.d).right h.d).right h.d).right h5)).sub
    ((((((((x0).right (h.label 29)).right (h.label 26)).right h.d).right h.d).right h.d).right h.t).right h6)).add
    (((((((x0).right (h.label 29)).right (h.label 26)).right h.d).right h.t).right h.t).right h7)).add
    ((((((((x0).right (h.label 28)).right (h.label 27)).right h.d).right h.d).right h.d).right h.t).right h8)).sub
    (((((((x0).right (h.label 28)).right (h.label 27)).right h.d).right h.t).right h.t).right h9)).add
    ((((((x0).right (h.label 23)).right h.c).right h.d).right h.d).right h9)).sub
    ((((x0).right (h.label 23)).right h.c).right h.t)).add
    ((((((((x0).right (h.label 23)).right h.d).right h.d).right h.d).right h.d).right h.d).right h10)).add
    (((((((x0).right (h.label 23)).right h.d).right h.d).right h.d).right h.t).right h11)).sub
    ((((((x0).right (h.label 23)).right h.d).right h.t).right h.t).right h3)).sub
    (((((((((x1).right (h.label 30)).right (h.label 30)).right h.c).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h12)).add
    ((((((((x1).right (h.label 30)).right (h.label 30)).right h.c).right h.t).right h.cond.label.le).right h.cond.label.le).right h13)).add
    (((((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h14)).sub
    ((((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h15)

#print axioms err10g1
#print axioms small10g1

def err10g2 (x : Upper.Raw K) (μ t c _s r : K) :=
  x.a*x.b*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*(μ^2*t)*x.z*x.z*(2439/16)
    +x.a*x.b*x.y 28*(μ^3*c)*(μ*x.d)*(μ*x.d)*(630)
    -x.a*x.b*x.y 28*(μ^3*c)*(μ^2*t)*(90)
    -x.a*x.b*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1133)
    +x.a*x.b*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(2808)
    -x.a*x.b*x.y 28*(μ*x.d)*(μ^2*t)*(μ^2*t)*(501)
    +x.a*(μ*x.g)*x.y 30*x.y 30*(μ^3*c)*(μ*x.d)*x.z*x.z*(237/32)
    -x.a*(μ*x.g)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(789/32)
    +x.a*(μ*x.g)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*x.z*x.z*(1143/32)
    -x.a*(μ*x.g)*x.y 30*x.y 30*(μ^2*t)*(μ^2*t)*x.z*x.z*(27/16)
    -x.a*(μ*x.g)*x.y 28*(μ^3*c)*(μ*x.d)*(24)
    +x.a*(μ*x.g)*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(78)
    -x.a*(μ*x.g)*x.y 28*(μ*x.d)*(μ*x.d)*(μ^2*t)*(118)
    +x.a*(μ*x.g)*x.y 28*(μ^2*t)*(μ^2*t)*(6)
    +x.a*(μ^2*r)*x.y 30*x.y 30*(μ^3*c)*x.z*x.z*(21/8)
    -x.a*(μ^2*r)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(831/32)
    +x.a*(μ^2*r)*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*x.z*x.z*(711/32)
    -x.a*(μ^2*r)*x.y 28*(μ^3*c)*(8)
    +x.a*(μ^2*r)*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(82)
    -x.a*(μ^2*r)*x.y 28*(μ*x.d)*(μ^2*t)*(72)
    +x.b*(μ*x.f)*x.y 30*x.y 30*(μ^3*c)*(μ*x.d)*x.z*x.z*(237/32)
    -x.b*(μ*x.f)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(789/32)
    +x.b*(μ*x.f)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*x.z*x.z*(1143/32)
    -x.b*(μ*x.f)*x.y 30*x.y 30*(μ^2*t)*(μ^2*t)*x.z*x.z*(27/16)

theorem small10g2 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err10g2 x μ t c s r) := by
  have x0 := ((h.a).mul h.b).tiny h.cond.c11 (by ac_rfl)
  have h0 : v (2439/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2439 16 (by decide) (by decide)
  have h1 : v 630≤1 := by simpa only [Nat.cast_ofNat] using (h.num 630 (by decide)).le
  have h2 : v 90≤1 := by simpa only [Nat.cast_ofNat] using (h.num 90 (by decide)).le
  have h3 : v 1133≤1 := by simpa only [Nat.cast_ofNat] using (h.num 1133 (by decide)).le
  have h4 : v 2808≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2808 (by decide)).le
  have h5 : v 501≤1 := by simpa only [Nat.cast_ofNat] using (h.num 501 (by decide)).le
  have x1 := ((h.a).mul h.g).tiny h.cond.c11 (by ac_rfl)
  have h6 : v (237/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 237 32 (by decide) (by decide)
  have h7 : v (789/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 789 32 (by decide) (by decide)
  have h8 : v (1143/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 1143 32 (by decide) (by decide)
  have h9 : v (27/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 27 16 (by decide) (by decide)
  have h10 : v 24≤1 := by simpa only [Nat.cast_ofNat] using (h.num 24 (by decide)).le
  have h11 : v 78≤1 := by simpa only [Nat.cast_ofNat] using (h.num 78 (by decide)).le
  have h12 : v 118≤1 := by simpa only [Nat.cast_ofNat] using (h.num 118 (by decide)).le
  have h13 : v 6≤1 := by simpa only [Nat.cast_ofNat] using (h.num 6 (by decide)).le
  have x2 := ((h.a).mul h.r).tiny h.cond.c11 (by ac_rfl)
  have h14 : v (21/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 8 (by decide) (by decide)
  have h15 : v (831/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 831 32 (by decide) (by decide)
  have h16 : v (711/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 711 32 (by decide) (by decide)
  have h17 : v 8≤1 := by simpa only [Nat.cast_ofNat] using (h.num 8 (by decide)).le
  have h18 : v 82≤1 := by simpa only [Nat.cast_ofNat] using (h.num 82 (by decide)).le
  have h19 : v 72≤1 := by simpa only [Nat.cast_ofNat] using (h.num 72 (by decide)).le
  have x3 := ((h.b).mul h.f).tiny h.cond.c11 (by ac_rfl)
  unfold err10g2
  exact (((((((((((((((((((((((((((((((x0).right (h.label 30)).right (h.label 30)).right h.d).right h.t).right h.t).right h.cond.label.le).right h.cond.label.le).right h0).add
    ((((((x0).right (h.label 28)).right h.c).right h.d).right h.d).right h1)).sub
    (((((x0).right (h.label 28)).right h.c).right h.t).right h2)).sub
    ((((((((x0).right (h.label 28)).right h.d).right h.d).right h.d).right h.d).right h.d).right h3)).add
    (((((((x0).right (h.label 28)).right h.d).right h.d).right h.d).right h.t).right h4)).sub
    ((((((x0).right (h.label 28)).right h.d).right h.t).right h.t).right h5)).add
    ((((((((x1).right (h.label 30)).right (h.label 30)).right h.c).right h.d).right h.cond.label.le).right h.cond.label.le).right h6)).sub
    ((((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h7)).add
    (((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h8)).sub
    ((((((((x1).right (h.label 30)).right (h.label 30)).right h.t).right h.t).right h.cond.label.le).right h.cond.label.le).right h9)).sub
    (((((x1).right (h.label 28)).right h.c).right h.d).right h10)).add
    (((((((x1).right (h.label 28)).right h.d).right h.d).right h.d).right h.d).right h11)).sub
    ((((((x1).right (h.label 28)).right h.d).right h.d).right h.t).right h12)).add
    (((((x1).right (h.label 28)).right h.t).right h.t).right h13)).add
    (((((((x2).right (h.label 30)).right (h.label 30)).right h.c).right h.cond.label.le).right h.cond.label.le).right h14)).sub
    (((((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h15)).add
    ((((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h16)).sub
    ((((x2).right (h.label 28)).right h.c).right h17)).add
    ((((((x2).right (h.label 28)).right h.d).right h.d).right h.d).right h18)).sub
    (((((x2).right (h.label 28)).right h.d).right h.t).right h19)).add
    ((((((((x3).right (h.label 30)).right (h.label 30)).right h.c).right h.d).right h.cond.label.le).right h.cond.label.le).right h6)).sub
    ((((((((((x3).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h7)).add
    (((((((((x3).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h8)).sub
    ((((((((x3).right (h.label 30)).right (h.label 30)).right h.t).right h.t).right h.cond.label.le).right h.cond.label.le).right h9)

#print axioms err10g2
#print axioms small10g2

def err10g3 (x : Upper.Raw K) (μ t c s _r : K) :=
  -(x.b*(μ*x.f)*x.y 28*(μ^3*c)*(μ*x.d)*(24))
    +x.b*(μ*x.f)*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(78)
    -x.b*(μ*x.f)*x.y 28*(μ*x.d)*(μ*x.d)*(μ^2*t)*(118)
    +x.b*(μ*x.f)*x.y 28*(μ^2*t)*(μ^2*t)*(6)
    +x.b*(μ^2*s)*x.y 30*x.y 30*(μ^3*c)*x.z*x.z*(21/8)
    -x.b*(μ^2*s)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(831/32)
    +x.b*(μ^2*s)*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*x.z*x.z*(711/32)
    -x.b*(μ^2*s)*x.y 28*(μ^3*c)*(8)
    +x.b*(μ^2*s)*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(82)
    -x.b*(μ^2*s)*x.y 28*(μ*x.d)*(μ^2*t)*(72)
    -(μ*x.e)*x.y 30*x.y 30*(μ^3*c)*(μ*x.d)*x.z*x.z*(21/32)
    -(μ*x.e)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(9/64)
    -(μ*x.e)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*x.z*x.z*(153/64)
    +(μ*x.e)*x.y 30*x.y 30*(μ^2*t)*(μ^2*t)*x.z*x.z*(27/64)
    +(μ*x.e)*x.y 28*(μ^3*c)*(μ*x.d)*(2)
    +(μ*x.e)*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/2)
    +(μ*x.e)*x.y 28*(μ*x.d)*(μ*x.d)*(μ^2*t)*(15/2)
    -(μ*x.e)*x.y 28*(μ^2*t)*(μ^2*t)*(3/2)
    -(μ*x.f)*(μ*x.g)*x.y 30*x.y 30*(μ^3*c)*x.z*x.z*(3/16)
    +(μ*x.f)*(μ*x.g)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(13/8)
    -(μ*x.f)*(μ*x.g)*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*x.z*x.z*(9/8)
    +(μ*x.f)*(μ*x.g)*x.y 28*(μ^3*c)*(2/3)
    -(μ*x.f)*(μ*x.g)*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(46/9)
    +(μ*x.f)*(μ*x.g)*x.y 28*(μ*x.d)*(μ^2*t)*(4)

theorem small10g3 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err10g3 x μ t c s r) := by
  have x0 := ((h.b).mul h.f).tiny h.cond.c11 (by ac_rfl)
  have h0 : v 24≤1 := by simpa only [Nat.cast_ofNat] using (h.num 24 (by decide)).le
  have h1 : v 78≤1 := by simpa only [Nat.cast_ofNat] using (h.num 78 (by decide)).le
  have h2 : v 118≤1 := by simpa only [Nat.cast_ofNat] using (h.num 118 (by decide)).le
  have h3 : v 6≤1 := by simpa only [Nat.cast_ofNat] using (h.num 6 (by decide)).le
  have x1 := ((h.b).mul h.s).tiny h.cond.c11 (by ac_rfl)
  have h4 : v (21/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 8 (by decide) (by decide)
  have h5 : v (831/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 831 32 (by decide) (by decide)
  have h6 : v (711/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 711 32 (by decide) (by decide)
  have h7 : v 8≤1 := by simpa only [Nat.cast_ofNat] using (h.num 8 (by decide)).le
  have h8 : v 82≤1 := by simpa only [Nat.cast_ofNat] using (h.num 82 (by decide)).le
  have h9 : v 72≤1 := by simpa only [Nat.cast_ofNat] using (h.num 72 (by decide)).le
  have x2 := (h.e).tiny h.cond.c11 (by ac_rfl)
  have h10 : v (21/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  have h11 : v (9/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 9 64 (by decide) (by decide)
  have h12 : v (153/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 153 64 (by decide) (by decide)
  have h13 : v (27/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 27 64 (by decide) (by decide)
  have h14 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have h15 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 2 (by decide) (by decide)
  have h16 : v (15/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 15 2 (by decide) (by decide)
  have h17 : v (3/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have x3 := ((h.f).mul h.g).tiny h.cond.c11 (by ac_rfl)
  have h18 : v (3/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 16 (by decide) (by decide)
  have h19 : v (13/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 13 8 (by decide) (by decide)
  have h20 : v (9/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 9 8 (by decide) (by decide)
  have h21 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have h22 : v (46/9:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 46 9 (by decide) (by decide)
  have h23 : v 4≤1 := by simpa only [Nat.cast_ofNat] using (h.num 4 (by decide)).le
  unfold err10g3
  exact ((((((((((((((((((((((((((((x0).right (h.label 28)).right h.c).right h.d).right h0).neg).add
    (((((((x0).right (h.label 28)).right h.d).right h.d).right h.d).right h.d).right h1)).sub
    ((((((x0).right (h.label 28)).right h.d).right h.d).right h.t).right h2)).add
    (((((x0).right (h.label 28)).right h.t).right h.t).right h3)).add
    (((((((x1).right (h.label 30)).right (h.label 30)).right h.c).right h.cond.label.le).right h.cond.label.le).right h4)).sub
    (((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h5)).add
    ((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h6)).sub
    ((((x1).right (h.label 28)).right h.c).right h7)).add
    ((((((x1).right (h.label 28)).right h.d).right h.d).right h.d).right h8)).sub
    (((((x1).right (h.label 28)).right h.d).right h.t).right h9)).sub
    ((((((((x2).right (h.label 30)).right (h.label 30)).right h.c).right h.d).right h.cond.label.le).right h.cond.label.le).right h10)).sub
    ((((((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h11)).sub
    (((((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h12)).add
    ((((((((x2).right (h.label 30)).right (h.label 30)).right h.t).right h.t).right h.cond.label.le).right h.cond.label.le).right h13)).add
    (((((x2).right (h.label 28)).right h.c).right h.d).right h14)).add
    (((((((x2).right (h.label 28)).right h.d).right h.d).right h.d).right h.d).right h15)).add
    ((((((x2).right (h.label 28)).right h.d).right h.d).right h.t).right h16)).sub
    (((((x2).right (h.label 28)).right h.t).right h.t).right h17)).sub
    (((((((x3).right (h.label 30)).right (h.label 30)).right h.c).right h.cond.label.le).right h.cond.label.le).right h18)).add
    (((((((((x3).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h19)).sub
    ((((((((x3).right (h.label 30)).right (h.label 30)).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h20)).add
    ((((x3).right (h.label 28)).right h.c).right h21)).sub
    ((((((x3).right (h.label 28)).right h.d).right h.d).right h.d).right h22)).add
    (((((x3).right (h.label 28)).right h.d).right h.t).right h23)

#print axioms err10g3
#print axioms small10g3

def err10g4 (x : Upper.Raw K) (μ t c s r : K) :=
  (μ*x.f)*(μ^2*r)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*x.z*x.z*(51/32)
    -(μ*x.f)*(μ^2*r)*x.y 30*x.y 30*(μ^2*t)*x.z*x.z*(9/16)
    -(μ*x.f)*(μ^2*r)*x.y 28*(μ*x.d)*(μ*x.d)*(5)
    +(μ*x.f)*(μ^2*r)*x.y 28*(μ^2*t)*(2)
    +(μ*x.g)*(μ^2*s)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*x.z*x.z*(51/32)
    -(μ*x.g)*(μ^2*s)*x.y 30*x.y 30*(μ^2*t)*x.z*x.z*(9/16)
    -(μ*x.g)*(μ^2*s)*x.y 28*(μ*x.d)*(μ*x.d)*(5)
    +(μ*x.g)*(μ^2*s)*x.y 28*(μ^2*t)*(2)
    +(μ^2*r)*(μ^2*s)*x.y 30*x.y 30*(μ*x.d)*x.z*x.z*(21/16)
    -(μ^2*r)*(μ^2*s)*x.y 28*(μ*x.d)*(4)
    -x.a*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)*(μ*x.d)*(1141/128)
    +x.a*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ^3*c)*(μ^2*t)*(133/64)
    +x.a*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/12)
    -x.a*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(1493/64)
    +x.a*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ^2*t)*(μ^2*t)*(413/64)
    +x.a*x.z*x.z*x.y 30*x.y 27*(μ^3*c)*(μ*x.d)*(μ*x.d)*(77/8)
    -x.a*x.z*x.z*x.y 30*x.y 27*(μ^3*c)*(μ^2*t)*(9/4)
    +x.a*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/12)
    +x.a*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(25)
    -x.a*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ^2*t)*(μ^2*t)*(7)
    +(μ*x.f)*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)*(119/192)
    -(μ*x.f)*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(175/4608)
    +(μ*x.f)*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ^2*t)*(1201/768)
    -(μ*x.f)*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ^2*t)*(μ^2*t)*(59/1536)

theorem small10g4 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err10g4 x μ t c s r) := by
  have x0 := ((h.f).mul h.r).tiny h.cond.c11 (by ac_rfl)
  have h0 : v (51/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 51 32 (by decide) (by decide)
  have h1 : v (9/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 9 16 (by decide) (by decide)
  have h2 : v 5≤1 := by simpa only [Nat.cast_ofNat] using (h.num 5 (by decide)).le
  have h3 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have x1 := ((h.g).mul h.s).tiny h.cond.c11 (by ac_rfl)
  have x2 := ((h.r).mul h.s).tiny h.cond.c11 (by ac_rfl)
  have h4 : v (21/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 16 (by decide) (by decide)
  have h5 : v 4≤1 := by simpa only [Nat.cast_ofNat] using (h.num 4 (by decide)).le
  have x3 := (((h.a).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.c12 (by ac_rfl)
  have h6 : v (1141/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 1141 128 (by decide) (by decide)
  have h7 : v (133/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 133 64 (by decide) (by decide)
  have h8 : v (1/12:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 12 (by decide) (by decide)
  have h9 : v (1493/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 1493 64 (by decide) (by decide)
  have h10 : v (413/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 413 64 (by decide) (by decide)
  have h11 : v (77/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 77 8 (by decide) (by decide)
  have h12 : v (9/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 9 4 (by decide) (by decide)
  have h13 : v 25≤1 := by simpa only [Nat.cast_ofNat] using (h.num 25 (by decide)).le
  have h14 : v 7≤1 := by simpa only [Nat.cast_ofNat] using (h.num 7 (by decide)).le
  have x4 := (((h.f).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.c12 (by ac_rfl)
  have h15 : v (119/192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 119 192 (by decide) (by decide)
  have h16 : v (175/4608:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 175 4608 (by decide) (by decide)
  have h17 : v (1201/768:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 1201 768 (by decide) (by decide)
  have h18 : v (59/1536:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 59 1536 (by decide) (by decide)
  unfold err10g4
  exact ((((((((((((((((((((((((((((((x0).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h0).sub
    (((((((x0).right (h.label 30)).right (h.label 30)).right h.t).right h.cond.label.le).right h.cond.label.le).right h1)).sub
    (((((x0).right (h.label 28)).right h.d).right h.d).right h2)).add
    ((((x0).right (h.label 28)).right h.t).right h3)).add
    ((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h0)).sub
    (((((((x1).right (h.label 30)).right (h.label 30)).right h.t).right h.cond.label.le).right h.cond.label.le).right h1)).sub
    (((((x1).right (h.label 28)).right h.d).right h.d).right h2)).add
    ((((x1).right (h.label 28)).right h.t).right h3)).add
    (((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.cond.label.le).right h.cond.label.le).right h4)).sub
    ((((x2).right (h.label 28)).right h.d).right h5)).sub
    ((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.c).right h.d).right h.d).right h6)).add
    (((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.c).right h.t).right h7)).add
    ((((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.d).right h.d).right h8)).sub
    (((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.t).right h9)).add
    ((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.t).right h.t).right h10)).add
    (((((((x3).right (h.label 30)).right (h.label 27)).right h.c).right h.d).right h.d).right h11)).sub
    ((((((x3).right (h.label 30)).right (h.label 27)).right h.c).right h.t).right h12)).add
    (((((((((x3).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.d).right h.d).right h.d).right h8)).add
    ((((((((x3).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.d).right h.t).right h13)).sub
    (((((((x3).right (h.label 30)).right (h.label 27)).right h.d).right h.t).right h.t).right h14)).add
    (((((((x4).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.c).right h.d).right h15)).sub
    (((((((((x4).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.d).right h16)).add
    ((((((((x4).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.t).right h17)).sub
    (((((((x4).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.t).right h.t).right h18)

#print axioms err10g4
#print axioms small10g4

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
