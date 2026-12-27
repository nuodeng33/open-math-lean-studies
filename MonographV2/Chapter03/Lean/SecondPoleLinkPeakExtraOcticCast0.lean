import SecondPoleLinkPeakExtraOcticNarrow
import SecondPoleLinkPeakExtraOcticRow6
import SecondPoleLinkPeakExtraOcticFilter5

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}
variable {A B : Γ}
def err6g0 (x : Upper.Raw K) (μ t _c s r : K) :=
  -(x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(21/64))
    +x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ^2*t)*(63/128)
    +x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/3)
    -x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ^2*t)*(1/2)
    -x.b*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(15)
    +x.b*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*x.z*x.z*(225/16)
    +x.b*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(50)
    -x.b*x.y 28*(μ*x.d)*(μ*x.d)*(μ^2*t)*(45)
    +(μ*x.g)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(29/32)
    -(μ*x.g)*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*x.z*x.z*(21/32)
    -(μ*x.g)*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(3)
    +(μ*x.g)*x.y 28*(μ*x.d)*(μ^2*t)*(2)
    +(μ^2*r)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*x.z*x.z*(27/32)
    -(μ^2*r)*x.y 28*(μ*x.d)*(μ*x.d)*(3)
    +x.a*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(7/2)
    +x.a*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ^2*t)*(7/2)
    -x.a*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(4)
    -x.a*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ^2*t)*(4)
    -(μ*x.f)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(7/72)
    -(μ*x.f)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ^2*t)*(7/12)
    +(μ*x.f)*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/9)
    +(μ*x.f)*x.z*x.y 27*(μ*x.d)*(μ^2*t)*(2/3)
    -(μ^2*s)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(7/8)
    +(μ^2*s)*x.z*x.y 27*(μ*x.d)*(μ*x.d)

theorem small6g0At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*B) (err6g0 x μ t c s r) := by
  have x0 := (((Radius.z v x)).mul (Radius.z v x)).tiny w.b02 (by ac_rfl)
  have h0 : v (21/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 64 (by decide) (by decide)
  have h1 : v (63/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 63 128 (by decide) (by decide)
  have h2 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 3 (by decide) (by decide)
  have h3 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 2 (by decide) (by decide)
  have x1 := (h.b).tiny w.b1 (by ac_rfl)
  have h4 : v 15≤1 := by simpa only [Nat.cast_ofNat] using (h.num 15 (by decide)).le
  have h5 : v (225/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 225 16 (by decide) (by decide)
  have h6 : v 50≤1 := by simpa only [Nat.cast_ofNat] using (h.num 50 (by decide)).le
  have h7 : v 45≤1 := by simpa only [Nat.cast_ofNat] using (h.num 45 (by decide)).le
  have x2 := (h.g).tiny w.b1 (by ac_rfl)
  have h8 : v (29/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 29 32 (by decide) (by decide)
  have h9 : v (21/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  have h10 : v 3≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3 (by decide)).le
  have h11 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have x3 := (h.r).tiny w.b1 (by ac_rfl)
  have h12 : v (27/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 27 32 (by decide) (by decide)
  have x4 := ((h.a).mul (Radius.z v x)).tiny w.b11 (by ac_rfl)
  have h13 : v (7/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 2 (by decide) (by decide)
  have h14 : v 4≤1 := by simpa only [Nat.cast_ofNat] using (h.num 4 (by decide)).le
  have x5 := ((h.f).mul (Radius.z v x)).tiny w.b11 (by ac_rfl)
  have h15 : v (7/72:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 72 (by decide) (by decide)
  have h16 : v (7/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have h17 : v (1/9:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 9 (by decide) (by decide)
  have h18 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have x6 := ((h.s).mul (Radius.z v x)).tiny w.b11 (by ac_rfl)
  have h19 : v (7/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  unfold err6g0
  exact ((((((((((((((((((((((((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.d).right h0).neg).add
    ((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.t).right h1)).add
    ((((((((x0).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.d).right h.d).right h2)).sub
    (((((((x0).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.t).right h3)).sub
    ((((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h4)).add
    (((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h5)).add
    (((((((x1).right (h.label 28)).right h.d).right h.d).right h.d).right h.d).right h6)).sub
    ((((((x1).right (h.label 28)).right h.d).right h.d).right h.t).right h7)).add
    (((((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h8)).sub
    ((((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h9)).sub
    ((((((x2).right (h.label 28)).right h.d).right h.d).right h.d).right h10)).add
    (((((x2).right (h.label 28)).right h.d).right h.t).right h11)).add
    ((((((((x3).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h12)).sub
    (((((x3).right (h.label 28)).right h.d).right h.d).right h10)).add
    ((((((((x4).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.d).right h13)).add
    (((((((x4).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.t).right h13)).sub
    (((((((x4).right (h.label 27)).right h.d).right h.d).right h.d).right h.d).right h14)).sub
    ((((((x4).right (h.label 27)).right h.d).right h.d).right h.t).right h14)).sub
    (((((((x5).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h15)).sub
    ((((((x5).right (h.label 30)).right (h.label 29)).right h.d).right h.t).right h16)).add
    ((((((x5).right (h.label 27)).right h.d).right h.d).right h.d).right h17)).add
    (((((x5).right (h.label 27)).right h.d).right h.t).right h18)).sub
    ((((((x6).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h19)).add
    ((((x6).right (h.label 27)).right h.d).right h.d)

#print axioms small6g0At

theorem small6g0 (h : Radius v μ A B x t c s r) :
    Tiny v μ B (err6g0 x μ t c s r) := by
  simpa only [one_mul] using small6g0At h h.whole

#print axioms err6g0
#print axioms small6g0

def err6g1 (x : Upper.Raw K) (μ t c s r : K) :=
  -(x.a*x.b*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(10))
    +x.a*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/2)
    +x.a*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(1/2)
    -x.a*(μ^2*r)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(9/2)
    +x.b*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(5/3)
    -(μ*x.e)*x.z*x.y 30*(μ^3*c)*(1/4)
    -(μ*x.e)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/2)
    -(μ*x.f)*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(1/12)
    -(μ*x.f)*(μ*x.g)*x.z*x.y 30*(μ^2*t)*(1/12)
    +(μ*x.f)*(μ^2*r)*x.z*x.y 30*(μ*x.d)*(1/4)
    +(μ^2*r)*(μ^2*s)*x.z*x.y 30*(1/2)
    +x.a*x.a*x.b*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(160)
    -x.a*x.a*x.b*(μ*x.d)*(μ*x.d)*(μ^2*t)*(420)
    -x.a*x.a*(μ*x.g)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(122/3)
    +x.a*x.a*(μ*x.g)*(μ*x.d)*(μ^2*t)*(6)
    -x.a*x.a*(μ^2*r)*(μ*x.d)*(μ*x.d)*(18)
    -x.a*x.b*(μ*x.f)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(280/3)
    +x.a*x.b*(μ*x.f)*(μ*x.d)*(μ^2*t)*(80)
    +x.a*x.b*(μ^2*s)*(μ*x.d)*(μ*x.d)*(120)
    +x.a*(μ*x.e)*(μ^3*c)*(2)
    -x.a*(μ*x.e)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(16)
    +x.a*(μ*x.f)*(μ*x.g)*(μ*x.d)*(μ*x.d)*(34/3)
    -x.a*(μ*x.f)*(μ*x.g)*(μ^2*t)*(2)
    +x.a*(μ*x.f)*(μ^2*r)*(μ*x.d)*(6)

theorem small6g1At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*B) (err6g1 x μ t c s r) := by
  have x0 := (((h.a).mul h.b).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h0 : v 10≤1 := by simpa only [Nat.cast_ofNat] using (h.num 10 (by decide)).le
  have x1 := (((h.a).mul h.g).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h1 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 2 (by decide) (by decide)
  have x2 := (((h.a).mul h.r).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h2 : v (9/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 9 2 (by decide) (by decide)
  have x3 := (((h.b).mul h.f).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h3 : v (5/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 3 (by decide) (by decide)
  have x4 := ((h.e).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h4 : v (1/4:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 4 (by decide) (by decide)
  have x5 := (((h.f).mul h.g).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h5 : v (1/12:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 12 (by decide) (by decide)
  have x6 := (((h.f).mul h.r).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have x7 := (((h.r).mul h.s).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have x8 := (((h.a).mul h.a).mul h.b).tiny w.b21 (by ac_rfl)
  have h6 : v 160≤1 := by simpa only [Nat.cast_ofNat] using (h.num 160 (by decide)).le
  have h7 : v 420≤1 := by simpa only [Nat.cast_ofNat] using (h.num 420 (by decide)).le
  have x9 := (((h.a).mul h.a).mul h.g).tiny w.b21 (by ac_rfl)
  have h8 : v (122/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 122 3 (by decide) (by decide)
  have h9 : v 6≤1 := by simpa only [Nat.cast_ofNat] using (h.num 6 (by decide)).le
  have x10 := (((h.a).mul h.a).mul h.r).tiny w.b21 (by ac_rfl)
  have h10 : v 18≤1 := by simpa only [Nat.cast_ofNat] using (h.num 18 (by decide)).le
  have x11 := (((h.a).mul h.b).mul h.f).tiny w.b21 (by ac_rfl)
  have h11 : v (280/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 280 3 (by decide) (by decide)
  have h12 : v 80≤1 := by simpa only [Nat.cast_ofNat] using (h.num 80 (by decide)).le
  have x12 := (((h.a).mul h.b).mul h.s).tiny w.b21 (by ac_rfl)
  have h13 : v 120≤1 := by simpa only [Nat.cast_ofNat] using (h.num 120 (by decide)).le
  have x13 := ((h.a).mul h.e).tiny w.b21 (by ac_rfl)
  have h14 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have h15 : v 16≤1 := by simpa only [Nat.cast_ofNat] using (h.num 16 (by decide)).le
  have x14 := (((h.a).mul h.f).mul h.g).tiny w.b21 (by ac_rfl)
  have h16 : v (34/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 34 3 (by decide) (by decide)
  have x15 := (((h.a).mul h.f).mul h.r).tiny w.b21 (by ac_rfl)
  unfold err6g1
  exact ((((((((((((((((((((((((((((((x0).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h0).neg).add
    ((((((x1).right (h.label 30)).right h.d).right h.d).right h.d).right h1)).add
    (((((x1).right (h.label 30)).right h.d).right h.t).right h1)).sub
    (((((x2).right (h.label 30)).right h.d).right h.d).right h2)).add
    ((((((x3).right (h.label 30)).right h.d).right h.d).right h.d).right h3)).sub
    ((((x4).right (h.label 30)).right h.c).right h4)).sub
    ((((((x4).right (h.label 30)).right h.d).right h.d).right h.d).right h1)).sub
    (((((x5).right (h.label 30)).right h.d).right h.d).right h5)).sub
    ((((x5).right (h.label 30)).right h.t).right h5)).add
    ((((x6).right (h.label 30)).right h.d).right h4)).add
    (((x7).right (h.label 30)).right h1)).add
    ((((((x8).right h.d).right h.d).right h.d).right h.d).right h6)).sub
    (((((x8).right h.d).right h.d).right h.t).right h7)).sub
    (((((x9).right h.d).right h.d).right h.d).right h8)).add
    ((((x9).right h.d).right h.t).right h9)).sub
    ((((x10).right h.d).right h.d).right h10)).sub
    (((((x11).right h.d).right h.d).right h.d).right h11)).add
    ((((x11).right h.d).right h.t).right h12)).add
    ((((x12).right h.d).right h.d).right h13)).add
    (((x13).right h.c).right h14)).sub
    (((((x13).right h.d).right h.d).right h.d).right h15)).add
    ((((x14).right h.d).right h.d).right h16)).sub
    (((x14).right h.t).right h14)).add
    (((x15).right h.d).right h9)

#print axioms small6g1At

theorem small6g1 (h : Radius v μ A B x t c s r) :
    Tiny v μ B (err6g1 x μ t c s r) := by
  simpa only [one_mul] using small6g1At h h.whole

#print axioms err6g1
#print axioms small6g1

def err6g2 (x : Upper.Raw K) (μ t _c s r : K) :=
  -(x.a*(μ^2*r)*(μ^2*s)*(4))
    +x.b*(μ*x.f)*(μ*x.f)*(μ*x.d)*(μ*x.d)*(5)
    -x.b*(μ*x.f)*(μ*x.f)*(μ^2*t)*(5/3)
    -x.b*(μ^2*s)*(μ^2*s)*(3)
    +(μ*x.e)*(μ*x.f)*(μ*x.d)*(μ*x.d)
    +(μ*x.e)*(μ*x.f)*(μ^2*t)
    +(μ*x.e)*(μ^2*s)*(μ*x.d)*(3)
    -(μ*x.f)*(μ*x.f)*(μ*x.g)*(μ*x.d)*(5/9)
    -(μ*x.f)*(μ*x.f)*(μ^2*r)*(1/3)
    -(μ*x.f)*(μ*x.g)*(μ^2*s)*(2/3)

theorem small6g2At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*B) (err6g2 x μ t c s r) := by
  have x0 := (((h.a).mul h.r).mul h.s).tiny w.b21 (by ac_rfl)
  have h0 : v 4≤1 := by simpa only [Nat.cast_ofNat] using (h.num 4 (by decide)).le
  have x1 := (((h.b).mul h.f).mul h.f).tiny w.b21 (by ac_rfl)
  have h1 : v 5≤1 := by simpa only [Nat.cast_ofNat] using (h.num 5 (by decide)).le
  have h2 : v (5/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 3 (by decide) (by decide)
  have x2 := (((h.b).mul h.s).mul h.s).tiny w.b21 (by ac_rfl)
  have h3 : v 3≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3 (by decide)).le
  have x3 := ((h.e).mul h.f).tiny w.b21 (by ac_rfl)
  have x4 := ((h.e).mul h.s).tiny w.b21 (by ac_rfl)
  have x5 := (((h.f).mul h.f).mul h.g).tiny w.b21 (by ac_rfl)
  have h4 : v (5/9:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 9 (by decide) (by decide)
  have x6 := (((h.f).mul h.f).mul h.r).tiny w.b21 (by ac_rfl)
  have h5 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 3 (by decide) (by decide)
  have x7 := (((h.f).mul h.g).mul h.s).tiny w.b21 (by ac_rfl)
  have h6 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  unfold err6g2
  exact (((((((((((x0).right h0).neg).add
    ((((x1).right h.d).right h.d).right h1)).sub
    (((x1).right h.t).right h2)).sub
    ((x2).right h3)).add
    (((x3).right h.d).right h.d)).add
    ((x3).right h.t)).add
    (((x4).right h.d).right h3)).sub
    (((x5).right h.d).right h4)).sub
    ((x6).right h5)).sub
    ((x7).right h6)

#print axioms small6g2At

theorem small6g2 (h : Radius v μ A B x t c s r) :
    Tiny v μ B (err6g2 x μ t c s r) := by
  simpa only [one_mul] using small6g2At h h.whole

#print axioms err6g2
#print axioms small6g2
def keep6 (x : Upper.Raw K) (μ t _c s _r : K) :=
  7/12*x.y 29*x.y 28*(μ*x.d)^4- 7/8*x.y 29*x.y 28*(μ*x.d)^2*(μ^2*t)+15*x.y 29*x.a^2*(μ*x.d)^4
      - 15/2*x.y 29*x.a^2*(μ*x.d)^2*(μ^2*t)- 5/3*x.y 29*x.a*(μ*x.d)^3*(μ*x.f)
      +1/24*x.y 29*(μ*x.d)^2*(μ*x.f)^2+1/24*x.y 29*(μ*x.f)^2*(μ^2*t)- 1/8*x.y 29*(μ^2*s)^2
      - 2/3*x.y 25*(μ*x.d)^4+x.y 25*(μ*x.d)^2*(μ^2*t)

theorem filter6At [CharZero K] {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*B) (corr6 x μ t c s r-keep6 x μ t c s r) := by
  rw [show corr6 x μ t c s r-keep6 x μ t c s r=
      err6g0 x μ t c s r+err6g1 x μ t c s r+err6g2 x μ t c s r by
        unfold corr6 keep6 err6g0 err6g1 err6g2
        ring]
  exact ((small6g0At h w).add (small6g1At h w)).add (small6g2At h w)

#print axioms filter6At

theorem filter6 [CharZero K] (h : Radius v μ A B x t c s r) :
    Tiny v μ B (corr6 x μ t c s r-keep6 x μ t c s r) := by
  simpa only [one_mul] using filter6At h h.whole

#print axioms keep6
#print axioms filter6

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}

theorem clear4 [CharZero K] (x : Upper.Raw K) (μ t c s r A B : K)
    (ha : A≠0) (hb : B≠0) :
    value4 (sample x μ t c s r A B)=
      27*((main4 x μ t c s r+μ*keep4 x μ t c s r)/(A*B)) := by
  simp only [value4,sample,main4,keep4]
  field_simp
  ring

theorem limit4 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B)
    (d : Lower Y T V W P L O t c s r)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) : v (value4 (sample x μ t c s r A B))<1 := by
  have p := physical4 d l h b
  have e := Radius.both p ab rfl (filter4 k)
  have hp : 0<v (A*B) := pos_of_ne_zero ((_root_.map_ne_zero v).mpr (mul_ne_zero ha hb))
  have scalar : v 27=1 := by simpa only [Nat.cast_ofNat] using k.num 27 (by decide)
  rw [clear4 x μ t c s r A B ha hb,map_mul,map_div₀,scalar,one_mul,div_lt_one₀ hp,map_mul]
  exact e

#print axioms clear4
#print axioms limit4

theorem clear5 [CharZero K] (x : Upper.Raw K) (μ t c s r A B : K)
    (ha : A≠0) (_hb : B≠0) :
    value5 (sample x μ t c s r A B)=
      3*((main5 x μ t c s r+μ*keep5 x μ t c s r)/A) := by
  simp only [value5,sample,main5,keep5]
  field_simp
  ring

theorem limit5 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (hj : v B≤J)
    (d : Lower Y T V W P L O t c s r)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) : v (value5 (sample x μ t c s r A B))<1 := by
  have p := physical5 d l h b
  have e := k.first p ab rfl hj (filter5 k)
  have hp : 0<v A := pos_of_ne_zero ((_root_.map_ne_zero v).mpr ha)
  have scalar : v 3=1 := by simpa only [Nat.cast_ofNat] using k.num 3 (by decide)
  rw [clear5 x μ t c s r A B ha hb,map_mul,map_div₀,scalar,one_mul,div_lt_one₀ hp]
  exact e

#print axioms clear5
#print axioms limit5

theorem clear6 [CharZero K] (x : Upper.Raw K) (μ t c s r A B : K)
    (ha : A≠0) (hb : B≠0) :
    value6 (sample x μ t c s r A B)=
      3*((main6 x μ t c s r+μ*keep6 x μ t c s r)/B) := by
  simp only [value6,sample,main6,keep6]
  field_simp
  ring

theorem limit6 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (hi : v A≤I)
    (d : Lower Y T V W P L O t c s r)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) : v (value6 (sample x μ t c s r A B))<1 := by
  have p := physical6 d l h b
  have e := k.second p ab rfl hi (filter6 k)
  have hp : 0<v B := pos_of_ne_zero ((_root_.map_ne_zero v).mpr hb)
  have scalar : v 3=1 := by simpa only [Nat.cast_ofNat] using k.num 3 (by decide)
  rw [clear6 x μ t c s r A B ha hb,map_mul,map_div₀,scalar,one_mul,div_lt_one₀ hp]
  exact e

#print axioms clear6
#print axioms limit6

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
