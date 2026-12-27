import SecondPoleLinkPeakExtraOcticNarrow
import SecondPoleLinkPeakExtraOcticRow6

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}
variable {A B : Γ}
def err4g0 (x : Upper.Raw K) (μ t _c _s _r : K) :=
  -(x.b*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(245/192))
    +x.b*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*(35/64)
    +(μ*x.g)*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(35/384)
    -x.z*x.y 30*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(105/256)
    +x.z*x.y 30*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ^2*t)*x.z*x.z*(203/512)
    +x.z*x.y 30*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(7/16)
    -x.z*x.y 30*x.y 30*x.y 27*(μ*x.d)*(μ^2*t)*x.z*x.z*(27/64)
    +x.z*x.y 30*x.y 29*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(21/32)
    -x.z*x.y 30*x.y 29*x.y 28*(μ*x.d)*(μ^2*t)*(21/32)
    -x.z*x.y 30*x.y 25*(μ*x.d)*(μ*x.d)*(μ*x.d)*(3/4)
    +x.z*x.y 30*x.y 25*(μ*x.d)*(μ^2*t)*(3/4)
    -x.z*x.y 29*x.y 26*(μ*x.d)*(μ*x.d)*(μ*x.d)*(3/4)
    +x.z*x.y 29*x.y 26*(μ*x.d)*(μ^2*t)*(3/4)
    +x.z*x.y 23*(μ*x.d)*(μ*x.d)*(μ*x.d)
    -x.z*x.y 23*(μ*x.d)*(μ^2*t)
    -x.a*x.b*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(405/4)
    +x.a*x.b*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*x.z*x.z*(225/8)
    +x.a*x.b*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(330)
    -x.a*x.b*x.y 28*(μ*x.d)*(μ^2*t)*(90)
    +x.a*(μ*x.g)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*x.z*x.z*(75/16)
    -x.a*(μ*x.g)*x.y 28*(μ*x.d)*(μ*x.d)*(15)
    +x.b*(μ*x.f)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*x.z*x.z*(75/16)
    -x.b*(μ*x.f)*x.y 28*(μ*x.d)*(μ*x.d)*(15)
    -(μ*x.e)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*x.z*x.z*(27/64)

theorem small4g0At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*(A*B)) (err4g0 x μ t c s r) := by
  have x0 := ((((w.b).mul (Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny (w.c03 h.cond) (by ac_rfl)
  have h0 : v (245/192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 245 192 (by decide) (by decide)
  have h1 : v (35/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 64 (by decide) (by decide)
  have x1 := ((((h.g).mul (Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.c03 (by ac_rfl)
  have h2 : v (35/384:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 384 (by decide) (by decide)
  have x2 := ((Radius.z v x)).tiny w.c1 (by ac_rfl)
  have h3 : v (105/256:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 105 256 (by decide) (by decide)
  have h4 : v (203/512:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 203 512 (by decide) (by decide)
  have h5 : v (7/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 16 (by decide) (by decide)
  have h6 : v (27/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 27 64 (by decide) (by decide)
  have h7 : v (21/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  have h8 : v (3/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have x3 := ((h.a).mul h.b).tiny w.c11 (by ac_rfl)
  have h9 : v (405/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 405 4 (by decide) (by decide)
  have h10 : v (225/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 225 8 (by decide) (by decide)
  have h11 : v 330≤1 := by simpa only [Nat.cast_ofNat] using (h.num 330 (by decide)).le
  have h12 : v 90≤1 := by simpa only [Nat.cast_ofNat] using (h.num 90 (by decide)).le
  have x4 := ((h.a).mul h.g).tiny w.c11 (by ac_rfl)
  have h13 : v (75/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 75 16 (by decide) (by decide)
  have h14 : v 15≤1 := by simpa only [Nat.cast_ofNat] using (h.num 15 (by decide)).le
  have x5 := ((h.b).mul h.f).tiny w.c11 (by ac_rfl)
  have x6 := (h.e).tiny w.c11 (by ac_rfl)
  unfold err4g0
  exact (((((((((((((((((((((((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h0).neg).add
    (((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.d).right h.t).right h1)).add
    (((((((x1).right (h.label 30)).right (h.label 30)).right (h.label 30)).shrink w.d w.pos).right h.d).right h2)).sub
    (((((((((((x2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h3)).add
    ((((((((((x2).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h4)).add
    ((((((((((x2).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h5)).sub
    (((((((((x2).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h6)).add
    ((((((((x2).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.d).right h.d).right h.d).right h7)).sub
    (((((((x2).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.d).right h.t).right h7)).sub
    (((((((x2).right (h.label 30)).right (h.label 25)).right h.d).right h.d).right h.d).right h8)).add
    ((((((x2).right (h.label 30)).right (h.label 25)).right h.d).right h.t).right h8)).sub
    (((((((x2).right (h.label 29)).right (h.label 26)).right h.d).right h.d).right h.d).right h8)).add
    ((((((x2).right (h.label 29)).right (h.label 26)).right h.d).right h.t).right h8)).add
    (((((x2).right (h.label 23)).right h.d).right h.d).right h.d)).sub
    ((((x2).right (h.label 23)).right h.d).right h.t)).sub
    (((((((((x3).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h9)).add
    ((((((((x3).right (h.label 30)).right (h.label 30)).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h10)).add
    ((((((x3).right (h.label 28)).right h.d).right h.d).right h.d).right h11)).sub
    (((((x3).right (h.label 28)).right h.d).right h.t).right h12)).add
    ((((((((x4).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h13)).sub
    (((((x4).right (h.label 28)).right h.d).right h.d).right h14)).add
    ((((((((x5).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h13)).sub
    (((((x5).right (h.label 28)).right h.d).right h.d).right h14)).sub
    ((((((((x6).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h6)

#print axioms small4g0At

theorem small4g0 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err4g0 x μ t c s r) := by
  simpa only [one_mul] using small4g0At h h.whole

#print axioms err4g0
#print axioms small4g0

def err4g1 (x : Upper.Raw K) (μ t _c _s _r : K) :=
  (μ*x.e)*x.y 28*(μ*x.d)*(μ*x.d)*(3/2)
    -(μ*x.f)*(μ*x.g)*x.y 30*x.y 30*(μ*x.d)*x.z*x.z*(7/32)
    +(μ*x.f)*(μ*x.g)*x.y 28*(μ*x.d)*(2/3)
    -x.a*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(889/192)
    +x.a*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ^2*t)*(133/64)
    +x.a*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(5)
    -x.a*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ^2*t)*(9/4)
    +(μ*x.f)*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(119/384)
    -(μ*x.f)*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(1/3)
    -x.a*x.a*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(91/6)
    +x.a*x.a*x.z*x.y 30*x.y 29*(μ*x.d)*(μ^2*t)*(21/8)
    +x.a*x.a*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(52/3)
    -x.a*x.a*x.z*x.y 27*(μ*x.d)*(μ^2*t)*(3)
    +x.a*(μ*x.f)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(7/3)
    -x.a*(μ*x.f)*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(8/3)
    -(μ*x.f)*(μ*x.f)*x.z*x.y 30*x.y 29*(μ*x.d)*(7/72)
    +(μ*x.f)*(μ*x.f)*x.z*x.y 27*(μ*x.d)*(1/9)
    +x.a*x.a*x.b*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(345)
    -x.a*x.a*x.b*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(75)
    -x.a*x.a*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(25/2)
    -x.a*x.b*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(20)
    +x.a*(μ*x.e)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(9/4)
    +x.a*(μ*x.f)*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(1/6)
    -(μ*x.e)*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(1/8)

theorem small4g1At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*(A*B)) (err4g1 x μ t c s r) := by
  have x0 := (h.e).tiny w.c11 (by ac_rfl)
  have h0 : v (3/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have x1 := ((h.f).mul h.g).tiny w.c11 (by ac_rfl)
  have h1 : v (7/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 32 (by decide) (by decide)
  have h2 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have x2 := (((h.a).mul (Radius.z v x)).mul (Radius.z v x)).tiny w.c12 (by ac_rfl)
  have h3 : v (889/192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 889 192 (by decide) (by decide)
  have h4 : v (133/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 133 64 (by decide) (by decide)
  have h5 : v 5≤1 := by simpa only [Nat.cast_ofNat] using (h.num 5 (by decide)).le
  have h6 : v (9/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 9 4 (by decide) (by decide)
  have x3 := (((h.f).mul (Radius.z v x)).mul (Radius.z v x)).tiny w.c12 (by ac_rfl)
  have h7 : v (119/384:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 119 384 (by decide) (by decide)
  have h8 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 3 (by decide) (by decide)
  have x4 := (((h.a).mul h.a).mul (Radius.z v x)).tiny w.c21 (by ac_rfl)
  have h9 : v (91/6:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 91 6 (by decide) (by decide)
  have h10 : v (21/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 8 (by decide) (by decide)
  have h11 : v (52/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 52 3 (by decide) (by decide)
  have h12 : v 3≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3 (by decide)).le
  have x5 := (((h.a).mul h.f).mul (Radius.z v x)).tiny w.c21 (by ac_rfl)
  have h13 : v (7/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 3 (by decide) (by decide)
  have h14 : v (8/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 8 3 (by decide) (by decide)
  have x6 := (((h.f).mul h.f).mul (Radius.z v x)).tiny w.c21 (by ac_rfl)
  have h15 : v (7/72:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 72 (by decide) (by decide)
  have h16 : v (1/9:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 9 (by decide) (by decide)
  have x7 := ((((h.a).mul h.a).mul h.b).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h17 : v 345≤1 := by simpa only [Nat.cast_ofNat] using (h.num 345 (by decide)).le
  have h18 : v 75≤1 := by simpa only [Nat.cast_ofNat] using (h.num 75 (by decide)).le
  have x8 := ((((h.a).mul h.a).mul h.g).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h19 : v (25/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 25 2 (by decide) (by decide)
  have x9 := ((((h.a).mul h.b).mul h.f).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h20 : v 20≤1 := by simpa only [Nat.cast_ofNat] using (h.num 20 (by decide)).le
  have x10 := (((h.a).mul h.e).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have x11 := ((((h.a).mul h.f).mul h.g).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h21 : v (1/6:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 6 (by decide) (by decide)
  have x12 := (((h.e).mul h.f).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h22 : v (1/8:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 8 (by decide) (by decide)
  unfold err4g1
  exact (((((((((((((((((((((((((((x0).right (h.label 28)).right h.d).right h.d).right h0).sub
    (((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.cond.label.le).right h.cond.label.le).right h1)).add
    ((((x1).right (h.label 28)).right h.d).right h2)).sub
    ((((((((x2).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h3)).add
    (((((((x2).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.t).right h4)).add
    (((((((x2).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.d).right h5)).sub
    ((((((x2).right (h.label 30)).right (h.label 27)).right h.d).right h.t).right h6)).add
    (((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h7)).sub
    ((((((x3).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h8)).sub
    (((((((x4).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h9)).add
    ((((((x4).right (h.label 30)).right (h.label 29)).right h.d).right h.t).right h10)).add
    ((((((x4).right (h.label 27)).right h.d).right h.d).right h.d).right h11)).sub
    (((((x4).right (h.label 27)).right h.d).right h.t).right h12)).add
    ((((((x5).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h13)).sub
    (((((x5).right (h.label 27)).right h.d).right h.d).right h14)).sub
    (((((x6).right (h.label 30)).right (h.label 29)).right h.d).right h15)).add
    ((((x6).right (h.label 27)).right h.d).right h16)).add
    ((((((x7).right (h.label 30)).right h.d).right h.d).right h.d).right h17)).sub
    (((((x7).right (h.label 30)).right h.d).right h.t).right h18)).sub
    (((((x8).right (h.label 30)).right h.d).right h.d).right h19)).sub
    (((((x9).right (h.label 30)).right h.d).right h.d).right h20)).add
    (((((x10).right (h.label 30)).right h.d).right h.d).right h6)).add
    ((((x11).right (h.label 30)).right h.d).right h21)).sub
    ((((x12).right (h.label 30)).right h.d).right h22)

#print axioms small4g1At

theorem small4g1 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err4g1 x μ t c s r) := by
  simpa only [one_mul] using small4g1At h h.whole

#print axioms err4g1
#print axioms small4g1

def err4g2 (x : Upper.Raw K) (μ t _c s _r : K) :=
  (μ*x.e)*(μ^2*s)*x.z*x.y 30*(1/8)
    +(μ*x.f)*(μ*x.f)*(μ*x.g)*x.z*x.y 30*(1/24)
    +x.a*x.a*x.a*x.b*(μ*x.d)*(μ*x.d)*(μ*x.d)*(6080/3)
    -x.a*x.a*x.a*x.b*(μ*x.d)*(μ^2*t)*(200)
    -x.a*x.a*x.a*(μ*x.g)*(μ*x.d)*(μ*x.d)*(100/3)
    -x.a*x.a*x.b*(μ*x.f)*(μ*x.d)*(μ*x.d)*(300)
    +x.a*x.a*(μ*x.e)*(μ*x.d)*(μ*x.d)*(9)
    +x.a*x.a*(μ*x.f)*(μ*x.g)*(μ*x.d)*(2)
    +x.a*x.b*(μ*x.f)*(μ*x.f)*(μ*x.d)*(40/3)
    -x.a*(μ*x.e)*(μ*x.f)*(μ*x.d)*(3)
    +x.a*(μ*x.e)*(μ^2*s)*(3)
    +x.a*(μ*x.f)*(μ*x.f)*(μ*x.g)*(1/9)
    -x.b*(μ*x.f)*(μ*x.f)*(μ*x.f)*(5/27)
    +(μ*x.e)*(μ*x.f)*(μ*x.f)*(1/6)

theorem small4g2At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*(A*B)) (err4g2 x μ t c s r) := by
  have x0 := (((h.e).mul h.s).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h0 : v (1/8:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 8 (by decide) (by decide)
  have x1 := ((((h.f).mul h.f).mul h.g).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h1 : v (1/24:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 24 (by decide) (by decide)
  have x2 := ((((h.a).mul h.a).mul h.a).mul h.b).tiny w.c31 (by ac_rfl)
  have h2 : v (6080/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 6080 3 (by decide) (by decide)
  have h3 : v 200≤1 := by simpa only [Nat.cast_ofNat] using (h.num 200 (by decide)).le
  have x3 := ((((h.a).mul h.a).mul h.a).mul h.g).tiny w.c31 (by ac_rfl)
  have h4 : v (100/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 100 3 (by decide) (by decide)
  have x4 := ((((h.a).mul h.a).mul h.b).mul h.f).tiny w.c31 (by ac_rfl)
  have h5 : v 300≤1 := by simpa only [Nat.cast_ofNat] using (h.num 300 (by decide)).le
  have x5 := (((h.a).mul h.a).mul h.e).tiny w.c31 (by ac_rfl)
  have h6 : v 9≤1 := by simpa only [Nat.cast_ofNat] using (h.num 9 (by decide)).le
  have x6 := ((((h.a).mul h.a).mul h.f).mul h.g).tiny w.c31 (by ac_rfl)
  have h7 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have x7 := ((((h.a).mul h.b).mul h.f).mul h.f).tiny w.c31 (by ac_rfl)
  have h8 : v (40/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 40 3 (by decide) (by decide)
  have x8 := (((h.a).mul h.e).mul h.f).tiny w.c31 (by ac_rfl)
  have h9 : v 3≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3 (by decide)).le
  have x9 := (((h.a).mul h.e).mul h.s).tiny w.c31 (by ac_rfl)
  have x10 := ((((h.a).mul h.f).mul h.f).mul h.g).tiny w.c31 (by ac_rfl)
  have h10 : v (1/9:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 9 (by decide) (by decide)
  have x11 := ((((h.b).mul h.f).mul h.f).mul h.f).tiny w.c31 (by ac_rfl)
  have h11 : v (5/27:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 27 (by decide) (by decide)
  have x12 := (((h.e).mul h.f).mul h.f).tiny w.c31 (by ac_rfl)
  have h12 : v (1/6:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 6 (by decide) (by decide)
  unfold err4g2
  exact (((((((((((((((x0).right (h.label 30)).right h0).add
    (((x1).right (h.label 30)).right h1)).add
    (((((x2).right h.d).right h.d).right h.d).right h2)).sub
    ((((x2).right h.d).right h.t).right h3)).sub
    ((((x3).right h.d).right h.d).right h4)).sub
    ((((x4).right h.d).right h.d).right h5)).add
    ((((x5).right h.d).right h.d).right h6)).add
    (((x6).right h.d).right h7)).add
    (((x7).right h.d).right h8)).sub
    (((x8).right h.d).right h9)).add
    ((x9).right h9)).add
    ((x10).right h10)).sub
    ((x11).right h11)).add
    ((x12).right h12)

#print axioms small4g2At

theorem small4g2 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err4g2 x μ t c s r) := by
  simpa only [one_mul] using small4g2At h h.whole

#print axioms err4g2
#print axioms small4g2
def keep4 (x : Upper.Raw K) (μ t _c _s _r : K) :=
  49/12*x.y 30*x.y 28*x.b*(μ*x.d)^3*x.z- 7/4*x.y 30*x.y 28*x.b*(μ*x.d)*(μ^2*t)*x.z
      - 7/24*x.y 30*x.y 28*(μ*x.d)^2*(μ*x.g)*x.z+49/12*x.y 29*x.y 28*x.a*(μ*x.d)^3
      - 7/4*x.y 29*x.y 28*x.a*(μ*x.d)*(μ^2*t)- 7/24*x.y 29*x.y 28*(μ*x.d)^2*(μ*x.f)
      +25*x.y 29*x.a^3*(μ*x.d)^3- 5*x.y 29*x.a^3*(μ*x.d)*(μ^2*t)- 5/2*x.y 29*x.a^2*(μ*x.d)^2*(μ*x.f)
      +1/216*x.y 29*(μ*x.f)^3- 14/3*x.y 26*x.b*(μ*x.d)^3*x.z+2*x.y 26*x.b*(μ*x.d)*(μ^2*t)*x.z
      +1/3*x.y 26*(μ*x.d)^2*(μ*x.g)*x.z- 14/3*x.y 25*x.a*(μ*x.d)^3+2*x.y 25*x.a*(μ*x.d)*(μ^2*t)
      +1/3*x.y 25*(μ*x.d)^2*(μ*x.f)

theorem filter4At [CharZero K] {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*(A*B)) (corr4 x μ t c s r-keep4 x μ t c s r) := by
  rw [show corr4 x μ t c s r-keep4 x μ t c s r=
      err4g0 x μ t c s r+err4g1 x μ t c s r+err4g2 x μ t c s r by
        unfold corr4 keep4 err4g0 err4g1 err4g2
        ring]
  exact ((small4g0At h w).add (small4g1At h w)).add (small4g2At h w)

#print axioms filter4At

theorem filter4 [CharZero K] (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (corr4 x μ t c s r-keep4 x μ t c s r) := by
  simpa only [one_mul] using filter4At h h.whole

#print axioms keep4
#print axioms filter4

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
def err5g0 (x : Upper.Raw K) (μ t _c s _r : K) :=
  -(x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(35/192))
    +x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*(35/128)
    -x.a*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(15)
    +x.a*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*x.z*x.z*(225/16)
    +x.a*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(50)
    -x.a*x.y 28*(μ*x.d)*(μ*x.d)*(μ^2*t)*(45)
    +(μ*x.f)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(29/32)
    -(μ*x.f)*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*x.z*x.z*(21/32)
    -(μ*x.f)*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(3)
    +(μ*x.f)*x.y 28*(μ*x.d)*(μ^2*t)*(2)
    +(μ^2*s)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*x.z*x.z*(27/32)
    -(μ^2*s)*x.y 28*(μ*x.d)*(μ*x.d)*(3)
    +x.a*x.a*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(65)
    -x.a*x.a*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*(75/2)
    -x.a*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(37/6)
    +x.a*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(1/2)
    -x.a*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(9/2)
    +(μ*x.f)*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(1/8)
    +(μ*x.f)*(μ*x.f)*x.z*x.y 30*(μ^2*t)*(1/8)
    +(μ*x.f)*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(1/4)
    -(μ^2*s)*(μ^2*s)*x.z*x.y 30*(1/8)
    +x.a*x.a*x.a*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1280/3)
    -x.a*x.a*x.a*(μ*x.d)*(μ*x.d)*(μ^2*t)*(100)
    -x.a*x.a*(μ*x.f)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(94)

theorem small5g0At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*A) (err5g0 x μ t c s r) := by
  have x0 := ((((Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.a03 (by ac_rfl)
  have h0 : v (35/192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 192 (by decide) (by decide)
  have h1 : v (35/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 128 (by decide) (by decide)
  have x1 := (h.a).tiny w.a1 (by ac_rfl)
  have h2 : v 15≤1 := by simpa only [Nat.cast_ofNat] using (h.num 15 (by decide)).le
  have h3 : v (225/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 225 16 (by decide) (by decide)
  have h4 : v 50≤1 := by simpa only [Nat.cast_ofNat] using (h.num 50 (by decide)).le
  have h5 : v 45≤1 := by simpa only [Nat.cast_ofNat] using (h.num 45 (by decide)).le
  have x2 := (h.f).tiny w.a1 (by ac_rfl)
  have h6 : v (29/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 29 32 (by decide) (by decide)
  have h7 : v (21/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  have h8 : v 3≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3 (by decide)).le
  have h9 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have x3 := (h.s).tiny w.a1 (by ac_rfl)
  have h10 : v (27/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 27 32 (by decide) (by decide)
  have x4 := (((h.a).mul h.a).mul (Radius.z v x)).tiny w.a21 (by ac_rfl)
  have h11 : v 65≤1 := by simpa only [Nat.cast_ofNat] using (h.num 65 (by decide)).le
  have h12 : v (75/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 75 2 (by decide) (by decide)
  have x5 := (((h.a).mul h.f).mul (Radius.z v x)).tiny w.a21 (by ac_rfl)
  have h13 : v (37/6:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 37 6 (by decide) (by decide)
  have h14 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 2 (by decide) (by decide)
  have x6 := (((h.a).mul h.s).mul (Radius.z v x)).tiny w.a21 (by ac_rfl)
  have h15 : v (9/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 9 2 (by decide) (by decide)
  have x7 := (((h.f).mul h.f).mul (Radius.z v x)).tiny w.a21 (by ac_rfl)
  have h16 : v (1/8:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 8 (by decide) (by decide)
  have x8 := (((h.f).mul h.s).mul (Radius.z v x)).tiny w.a21 (by ac_rfl)
  have h17 : v (1/4:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 4 (by decide) (by decide)
  have x9 := (((h.s).mul h.s).mul (Radius.z v x)).tiny w.a21 (by ac_rfl)
  have x10 := (((h.a).mul h.a).mul h.a).tiny w.a3 (by ac_rfl)
  have h18 : v (1280/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 1280 3 (by decide) (by decide)
  have h19 : v 100≤1 := by simpa only [Nat.cast_ofNat] using (h.num 100 (by decide)).le
  have x11 := (((h.a).mul h.a).mul h.f).tiny w.a3 (by ac_rfl)
  have h20 : v 94≤1 := by simpa only [Nat.cast_ofNat] using (h.num 94 (by decide)).le
  unfold err5g0
  exact ((((((((((((((((((((((((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).shrink w.d w.pos).right h.d).right h.d).right h.d).right h0).neg).add
    ((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).shrink w.d w.pos).right h.d).right h.t).right h1)).sub
    ((((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h2)).add
    (((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h3)).add
    (((((((x1).right (h.label 28)).right h.d).right h.d).right h.d).right h.d).right h4)).sub
    ((((((x1).right (h.label 28)).right h.d).right h.d).right h.t).right h5)).add
    (((((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h6)).sub
    ((((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h7)).sub
    ((((((x2).right (h.label 28)).right h.d).right h.d).right h.d).right h8)).add
    (((((x2).right (h.label 28)).right h.d).right h.t).right h9)).add
    ((((((((x3).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h10)).sub
    (((((x3).right (h.label 28)).right h.d).right h.d).right h8)).add
    (((((((x4).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h11)).sub
    ((((((x4).right (h.label 30)).right h.d).right h.d).right h.t).right h12)).sub
    ((((((x5).right (h.label 30)).right h.d).right h.d).right h.d).right h13)).add
    (((((x5).right (h.label 30)).right h.d).right h.t).right h14)).sub
    (((((x6).right (h.label 30)).right h.d).right h.d).right h15)).add
    (((((x7).right (h.label 30)).right h.d).right h.d).right h16)).add
    ((((x7).right (h.label 30)).right h.t).right h16)).add
    ((((x8).right (h.label 30)).right h.d).right h17)).sub
    (((x9).right (h.label 30)).right h16)).add
    ((((((x10).right h.d).right h.d).right h.d).right h.d).right h18)).sub
    (((((x10).right h.d).right h.d).right h.t).right h19)).sub
    (((((x11).right h.d).right h.d).right h.d).right h20)

#print axioms small5g0At

theorem small5g0 (h : Radius v μ A B x t c s r) :
    Tiny v μ A (err5g0 x μ t c s r) := by
  simpa only [one_mul] using small5g0At h h.whole

#print axioms err5g0
#print axioms small5g0

def err5g1 (x : Upper.Raw K) (μ t _c s _r : K) :=
  x.a*x.a*(μ*x.f)*(μ*x.d)*(μ^2*t)*(6)
    -x.a*x.a*(μ^2*s)*(μ*x.d)*(μ*x.d)*(18)
    +x.a*(μ*x.f)*(μ*x.f)*(μ*x.d)*(μ*x.d)*(7)
    +x.a*(μ*x.f)*(μ*x.f)*(μ^2*t)*(1/3)
    +x.a*(μ*x.f)*(μ^2*s)*(μ*x.d)*(6)
    -x.a*(μ^2*s)*(μ^2*s)*(3)
    -(μ*x.f)*(μ*x.f)*(μ*x.f)*(μ*x.d)*(5/27)
    -(μ*x.f)*(μ*x.f)*(μ^2*s)*(1/3)

theorem small5g1At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*A) (err5g1 x μ t c s r) := by
  have x0 := (((h.a).mul h.a).mul h.f).tiny w.a3 (by ac_rfl)
  have h0 : v 6≤1 := by simpa only [Nat.cast_ofNat] using (h.num 6 (by decide)).le
  have x1 := (((h.a).mul h.a).mul h.s).tiny w.a3 (by ac_rfl)
  have h1 : v 18≤1 := by simpa only [Nat.cast_ofNat] using (h.num 18 (by decide)).le
  have x2 := (((h.a).mul h.f).mul h.f).tiny w.a3 (by ac_rfl)
  have h2 : v 7≤1 := by simpa only [Nat.cast_ofNat] using (h.num 7 (by decide)).le
  have h3 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 3 (by decide) (by decide)
  have x3 := (((h.a).mul h.f).mul h.s).tiny w.a3 (by ac_rfl)
  have x4 := (((h.a).mul h.s).mul h.s).tiny w.a3 (by ac_rfl)
  have h4 : v 3≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3 (by decide)).le
  have x5 := (((h.f).mul h.f).mul h.f).tiny w.a3 (by ac_rfl)
  have h5 : v (5/27:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 27 (by decide) (by decide)
  have x6 := (((h.f).mul h.f).mul h.s).tiny w.a3 (by ac_rfl)
  unfold err5g1
  exact ((((((((((x0).right h.d).right h.t).right h0).sub
    ((((x1).right h.d).right h.d).right h1)).add
    ((((x2).right h.d).right h.d).right h2)).add
    (((x2).right h.t).right h3)).add
    (((x3).right h.d).right h0)).sub
    ((x4).right h4)).sub
    (((x5).right h.d).right h5)).sub
    ((x6).right h3)

#print axioms small5g1At

theorem small5g1 (h : Radius v μ A B x t c s r) :
    Tiny v μ A (err5g1 x μ t c s r) := by
  simpa only [one_mul] using small5g1At h h.whole

#print axioms err5g1
#print axioms small5g1
def keep5 (x : Upper.Raw K) (μ t _c _s _r : K) :=
  7/12*x.y 30*x.y 28*(μ*x.d)^4*x.z- 7/8*x.y 30*x.y 28*(μ*x.d)^2*(μ^2*t)*x.z- 2/3*x.y 26*(μ*x.d)^4*x.z
      +x.y 26*(μ*x.d)^2*(μ^2*t)*x.z

theorem filter5At [CharZero K] {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*A) (corr5 x μ t c s r-keep5 x μ t c s r) := by
  rw [show corr5 x μ t c s r-keep5 x μ t c s r=
      err5g0 x μ t c s r+err5g1 x μ t c s r by
        unfold corr5 keep5 err5g0 err5g1
        ring]
  exact (small5g0At h w).add (small5g1At h w)

#print axioms filter5At

theorem filter5 [CharZero K] (h : Radius v μ A B x t c s r) :
    Tiny v μ A (corr5 x μ t c s r-keep5 x μ t c s r) := by
  simpa only [one_mul] using filter5At h h.whole

#print axioms keep5
#print axioms filter5

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
