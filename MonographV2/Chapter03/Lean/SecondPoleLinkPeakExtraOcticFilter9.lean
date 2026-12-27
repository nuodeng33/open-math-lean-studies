import SecondPoleLinkPeakExtraOcticNarrow
import SecondPoleLinkPeakExtraOcticRow9

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}
variable {A B : Γ}
def err9g0 (x : Upper.Raw K) (μ t c _s _r : K) :=
  x.z*x.z*x.y 30*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)*(μ*x.d)*(77/128)
    +x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(77/384)
    +x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(77/96)
    +x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ^2*t)*(μ^2*t)*(77/128)
    -x.z*x.z*x.y 30*x.y 27*(μ^3*c)*(μ*x.d)*(μ*x.d)*(5/8)
    -x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(5/24)
    -x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(5/6)
    -x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ^2*t)*(μ^2*t)*(5/8)
    +x.b*x.y 30*x.y 30*(μ^3*c)*(μ*x.d)*(μ*x.d)*x.z*x.z*(225/16)
    +x.b*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(87/16)
    +x.b*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*x.z*x.z*(117/4)
    +x.b*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*(μ^2*t)*x.z*x.z*(99/16)
    -x.b*x.y 28*(μ^3*c)*(μ*x.d)*(μ*x.d)*(45)
    -x.b*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(19)
    -x.b*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(92)
    -x.b*x.y 28*(μ*x.d)*(μ^2*t)*(μ^2*t)*(21)
    -(μ*x.g)*x.y 30*x.y 30*(μ^3*c)*(μ*x.d)*x.z*x.z*(21/32)
    -(μ*x.g)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(19/64)
    -(μ*x.g)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*x.z*x.z*(21/16)
    -(μ*x.g)*x.y 30*x.y 30*(μ^2*t)*(μ^2*t)*x.z*x.z*(39/64)
    +(μ*x.g)*x.y 28*(μ^3*c)*(μ*x.d)*(2)
    +(μ*x.g)*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)
    +(μ*x.g)*x.y 28*(μ*x.d)*(μ*x.d)*(μ^2*t)*(4)
    +(μ*x.g)*x.y 28*(μ^2*t)*(μ^2*t)*(2)

theorem small9g0At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*B) (err9g0 x μ t c s r) := by
  have x0 := (((Radius.z v x)).mul (Radius.z v x)).tiny w.b02 (by ac_rfl)
  have h0 : v (77/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 77 128 (by decide) (by decide)
  have h1 : v (77/384:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 77 384 (by decide) (by decide)
  have h2 : v (77/96:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 77 96 (by decide) (by decide)
  have h3 : v (5/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have h4 : v (5/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 24 (by decide) (by decide)
  have h5 : v (5/6:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 6 (by decide) (by decide)
  have x1 := (h.b).tiny w.b1 (by ac_rfl)
  have h6 : v (225/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 225 16 (by decide) (by decide)
  have h7 : v (87/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 87 16 (by decide) (by decide)
  have h8 : v (117/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 117 4 (by decide) (by decide)
  have h9 : v (99/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 99 16 (by decide) (by decide)
  have h10 : v 45≤1 := by simpa only [Nat.cast_ofNat] using (h.num 45 (by decide)).le
  have h11 : v 19≤1 := by simpa only [Nat.cast_ofNat] using (h.num 19 (by decide)).le
  have h12 : v 92≤1 := by simpa only [Nat.cast_ofNat] using (h.num 92 (by decide)).le
  have h13 : v 21≤1 := by simpa only [Nat.cast_ofNat] using (h.num 21 (by decide)).le
  have x2 := (h.g).tiny w.b1 (by ac_rfl)
  have h14 : v (21/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  have h15 : v (19/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 19 64 (by decide) (by decide)
  have h16 : v (21/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 16 (by decide) (by decide)
  have h17 : v (39/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 39 64 (by decide) (by decide)
  have h18 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have h19 : v 4≤1 := by simpa only [Nat.cast_ofNat] using (h.num 4 (by decide)).le
  unfold err9g0
  exact ((((((((((((((((((((((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.c).right h.d).right h.d).right h0).add
    ((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.d).right h.d).right h1)).add
    (((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.t).right h2)).add
    ((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.t).right h.t).right h0)).sub
    (((((((x0).right (h.label 30)).right (h.label 27)).right h.c).right h.d).right h.d).right h3)).sub
    (((((((((x0).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.d).right h.d).right h.d).right h4)).sub
    ((((((((x0).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.d).right h.t).right h5)).sub
    (((((((x0).right (h.label 30)).right (h.label 27)).right h.d).right h.t).right h.t).right h3)).add
    (((((((((x1).right (h.label 30)).right (h.label 30)).right h.c).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h6)).add
    (((((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h7)).add
    ((((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h8)).add
    (((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.t).right h.t).right h.cond.label.le).right h.cond.label.le).right h9)).sub
    ((((((x1).right (h.label 28)).right h.c).right h.d).right h.d).right h10)).sub
    ((((((((x1).right (h.label 28)).right h.d).right h.d).right h.d).right h.d).right h.d).right h11)).sub
    (((((((x1).right (h.label 28)).right h.d).right h.d).right h.d).right h.t).right h12)).sub
    ((((((x1).right (h.label 28)).right h.d).right h.t).right h.t).right h13)).sub
    ((((((((x2).right (h.label 30)).right (h.label 30)).right h.c).right h.d).right h.cond.label.le).right h.cond.label.le).right h14)).sub
    ((((((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h15)).sub
    (((((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h16)).sub
    ((((((((x2).right (h.label 30)).right (h.label 30)).right h.t).right h.t).right h.cond.label.le).right h.cond.label.le).right h17)).add
    (((((x2).right (h.label 28)).right h.c).right h.d).right h18)).add
    ((((((x2).right (h.label 28)).right h.d).right h.d).right h.d).right h.d)).add
    ((((((x2).right (h.label 28)).right h.d).right h.d).right h.t).right h19)).add
    (((((x2).right (h.label 28)).right h.t).right h.t).right h18)

#print axioms small9g0At

theorem small9g0 (h : Radius v μ A B x t c s r) :
    Tiny v μ B (err9g0 x μ t c s r) := by
  simpa only [one_mul] using small9g0At h h.whole

#print axioms err9g0
#print axioms small9g0

def err9g1 (x : Upper.Raw K) (μ t c s r : K) :=
  -((μ^2*r)*x.y 30*x.y 30*(μ^3*c)*x.z*x.z*(21/32))
    -(μ^2*r)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(9/32)
    -(μ^2*r)*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*x.z*x.z*(63/32)
    +(μ^2*r)*x.y 28*(μ^3*c)*(2)
    +(μ^2*r)*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)
    +(μ^2*r)*x.y 28*(μ*x.d)*(μ^2*t)*(6)
    +x.a*x.z*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)*(μ*x.d)*(49/8)
    -x.a*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(67/24)
    +x.a*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(65/4)
    -x.a*x.z*x.y 30*x.y 29*(μ*x.d)*(μ^2*t)*(μ^2*t)*(7/8)
    -x.a*x.z*x.y 27*(μ^3*c)*(μ*x.d)*(μ*x.d)*(7)
    +x.a*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(13/3)
    -x.a*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(20)
    +x.a*x.z*x.y 27*(μ*x.d)*(μ^2*t)*(μ^2*t)
    -(μ*x.f)*x.z*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)*(7/12)
    +(μ*x.f)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(7/32)
    -(μ*x.f)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ^2*t)*(67/48)
    +(μ*x.f)*x.z*x.y 30*x.y 29*(μ^2*t)*(μ^2*t)*(1/32)
    +(μ*x.f)*x.z*x.y 27*(μ^3*c)*(μ*x.d)*(2/3)
    -(μ*x.f)*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/3)
    +(μ*x.f)*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ^2*t)*(5/3)
    -(μ^2*s)*x.z*x.y 30*x.y 29*(μ^3*c)*(31/48)
    +(μ^2*s)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/6)
    -(μ^2*s)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ^2*t)*(7/4)

theorem small9g1At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*B) (err9g1 x μ t c s r) := by
  have x0 := (h.r).tiny w.b1 (by ac_rfl)
  have h0 : v (21/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  have h1 : v (9/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 9 32 (by decide) (by decide)
  have h2 : v (63/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 63 32 (by decide) (by decide)
  have h3 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have h4 : v 6≤1 := by simpa only [Nat.cast_ofNat] using (h.num 6 (by decide)).le
  have x1 := ((h.a).mul (Radius.z v x)).tiny w.b11 (by ac_rfl)
  have h5 : v (49/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 49 8 (by decide) (by decide)
  have h6 : v (67/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 67 24 (by decide) (by decide)
  have h7 : v (65/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 65 4 (by decide) (by decide)
  have h8 : v (7/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  have h9 : v 7≤1 := by simpa only [Nat.cast_ofNat] using (h.num 7 (by decide)).le
  have h10 : v (13/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 13 3 (by decide) (by decide)
  have h11 : v 20≤1 := by simpa only [Nat.cast_ofNat] using (h.num 20 (by decide)).le
  have x2 := ((h.f).mul (Radius.z v x)).tiny w.b11 (by ac_rfl)
  have h12 : v (7/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have h13 : v (7/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 32 (by decide) (by decide)
  have h14 : v (67/48:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 67 48 (by decide) (by decide)
  have h15 : v (1/32:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 32 (by decide) (by decide)
  have h16 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have h17 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 3 (by decide) (by decide)
  have h18 : v (5/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 3 (by decide) (by decide)
  have x3 := ((h.s).mul (Radius.z v x)).tiny w.b11 (by ac_rfl)
  have h19 : v (31/48:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 31 48 (by decide) (by decide)
  have h20 : v (1/6:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 6 (by decide) (by decide)
  have h21 : v (7/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  unfold err9g1
  exact ((((((((((((((((((((((((((((((x0).right (h.label 30)).right (h.label 30)).right h.c).right h.cond.label.le).right h.cond.label.le).right h0).neg).sub
    (((((((((x0).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h1)).sub
    ((((((((x0).right (h.label 30)).right (h.label 30)).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h2)).add
    ((((x0).right (h.label 28)).right h.c).right h3)).add
    (((((x0).right (h.label 28)).right h.d).right h.d).right h.d)).add
    (((((x0).right (h.label 28)).right h.d).right h.t).right h4)).add
    (((((((x1).right (h.label 30)).right (h.label 29)).right h.c).right h.d).right h.d).right h5)).sub
    (((((((((x1).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.d).right h.d).right h6)).add
    ((((((((x1).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.t).right h7)).sub
    (((((((x1).right (h.label 30)).right (h.label 29)).right h.d).right h.t).right h.t).right h8)).sub
    ((((((x1).right (h.label 27)).right h.c).right h.d).right h.d).right h9)).add
    ((((((((x1).right (h.label 27)).right h.d).right h.d).right h.d).right h.d).right h.d).right h10)).sub
    (((((((x1).right (h.label 27)).right h.d).right h.d).right h.d).right h.t).right h11)).add
    (((((x1).right (h.label 27)).right h.d).right h.t).right h.t)).sub
    ((((((x2).right (h.label 30)).right (h.label 29)).right h.c).right h.d).right h12)).add
    ((((((((x2).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.d).right h13)).sub
    (((((((x2).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.t).right h14)).add
    ((((((x2).right (h.label 30)).right (h.label 29)).right h.t).right h.t).right h15)).add
    (((((x2).right (h.label 27)).right h.c).right h.d).right h16)).sub
    (((((((x2).right (h.label 27)).right h.d).right h.d).right h.d).right h.d).right h17)).add
    ((((((x2).right (h.label 27)).right h.d).right h.d).right h.t).right h18)).sub
    (((((x3).right (h.label 30)).right (h.label 29)).right h.c).right h19)).add
    (((((((x3).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h20)).sub
    ((((((x3).right (h.label 30)).right (h.label 29)).right h.d).right h.t).right h21)

#print axioms small9g1At

theorem small9g1 (h : Radius v μ A B x t c s r) :
    Tiny v μ B (err9g1 x μ t c s r) := by
  simpa only [one_mul] using small9g1At h h.whole

#print axioms err9g1
#print axioms small9g1

def err9g2 (x : Upper.Raw K) (μ t c s r : K) :=
  (μ^2*s)*x.z*x.y 27*(μ^3*c)*(2/3)
    -(μ^2*s)*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/3)
    +(μ^2*s)*x.z*x.y 27*(μ*x.d)*(μ^2*t)*(2)
    -x.a*x.b*x.z*x.y 30*(μ^3*c)*(μ*x.d)*(μ*x.d)*(15)
    -x.a*x.b*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(77)
    -x.a*x.b*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(18)
    -x.a*x.b*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(μ^2*t)*(9)
    +x.a*(μ*x.g)*x.z*x.y 30*(μ^3*c)*(μ*x.d)*(1/2)
    +x.a*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(41/12)
    +x.a*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*(4)
    +x.a*(μ*x.g)*x.z*x.y 30*(μ^2*t)*(μ^2*t)*(3/4)
    +x.a*(μ^2*r)*x.z*x.y 30*(μ^3*c)*(1/2)
    +x.a*(μ^2*r)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(13/2)
    +x.a*(μ^2*r)*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(3/2)
    +x.b*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(67/12)
    -x.b*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*(1/2)
    -x.b*(μ*x.f)*x.z*x.y 30*(μ^2*t)*(μ^2*t)*(1/4)
    +x.b*(μ^2*s)*x.z*x.y 30*(μ^3*c)*(1/2)
    +x.b*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(6)
    +(μ*x.e)*x.z*x.y 30*(μ^3*c)*(μ*x.d)*(1/4)
    +(μ*x.e)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/16)
    +(μ*x.e)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*(3/8)
    +(μ*x.e)*x.z*x.y 30*(μ^2*t)*(μ^2*t)*(3/16)
    -(μ*x.f)*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/4)

theorem small9g2At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*B) (err9g2 x μ t c s r) := by
  have x0 := ((h.s).mul (Radius.z v x)).tiny w.b11 (by ac_rfl)
  have h0 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have h1 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 3 (by decide) (by decide)
  have h2 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have x1 := (((h.a).mul h.b).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h3 : v 15≤1 := by simpa only [Nat.cast_ofNat] using (h.num 15 (by decide)).le
  have h4 : v 77≤1 := by simpa only [Nat.cast_ofNat] using (h.num 77 (by decide)).le
  have h5 : v 18≤1 := by simpa only [Nat.cast_ofNat] using (h.num 18 (by decide)).le
  have h6 : v 9≤1 := by simpa only [Nat.cast_ofNat] using (h.num 9 (by decide)).le
  have x2 := (((h.a).mul h.g).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h7 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 2 (by decide) (by decide)
  have h8 : v (41/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 41 12 (by decide) (by decide)
  have h9 : v 4≤1 := by simpa only [Nat.cast_ofNat] using (h.num 4 (by decide)).le
  have h10 : v (3/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have x3 := (((h.a).mul h.r).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h11 : v (13/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 13 2 (by decide) (by decide)
  have h12 : v (3/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have x4 := (((h.b).mul h.f).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h13 : v (67/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 67 12 (by decide) (by decide)
  have h14 : v (1/4:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 4 (by decide) (by decide)
  have x5 := (((h.b).mul h.s).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h15 : v 6≤1 := by simpa only [Nat.cast_ofNat] using (h.num 6 (by decide)).le
  have x6 := ((h.e).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h16 : v (1/16:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 16 (by decide) (by decide)
  have h17 : v (3/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 8 (by decide) (by decide)
  have h18 : v (3/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 16 (by decide) (by decide)
  have x7 := (((h.f).mul h.g).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  unfold err9g2
  exact ((((((((((((((((((((((((((x0).right (h.label 27)).right h.c).right h0).sub
    ((((((x0).right (h.label 27)).right h.d).right h.d).right h.d).right h1)).add
    (((((x0).right (h.label 27)).right h.d).right h.t).right h2)).sub
    ((((((x1).right (h.label 30)).right h.c).right h.d).right h.d).right h3)).sub
    ((((((((x1).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h.d).right h4)).sub
    (((((((x1).right (h.label 30)).right h.d).right h.d).right h.d).right h.t).right h5)).sub
    ((((((x1).right (h.label 30)).right h.d).right h.t).right h.t).right h6)).add
    (((((x2).right (h.label 30)).right h.c).right h.d).right h7)).add
    (((((((x2).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h8)).add
    ((((((x2).right (h.label 30)).right h.d).right h.d).right h.t).right h9)).add
    (((((x2).right (h.label 30)).right h.t).right h.t).right h10)).add
    ((((x3).right (h.label 30)).right h.c).right h7)).add
    ((((((x3).right (h.label 30)).right h.d).right h.d).right h.d).right h11)).add
    (((((x3).right (h.label 30)).right h.d).right h.t).right h12)).add
    (((((((x4).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h13)).sub
    ((((((x4).right (h.label 30)).right h.d).right h.d).right h.t).right h7)).sub
    (((((x4).right (h.label 30)).right h.t).right h.t).right h14)).add
    ((((x5).right (h.label 30)).right h.c).right h7)).add
    ((((((x5).right (h.label 30)).right h.d).right h.d).right h.d).right h15)).add
    (((((x6).right (h.label 30)).right h.c).right h.d).right h14)).add
    (((((((x6).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h16)).add
    ((((((x6).right (h.label 30)).right h.d).right h.d).right h.t).right h17)).add
    (((((x6).right (h.label 30)).right h.t).right h.t).right h18)).sub
    ((((((x7).right (h.label 30)).right h.d).right h.d).right h.d).right h14)

#print axioms small9g2At

theorem small9g2 (h : Radius v μ A B x t c s r) :
    Tiny v μ B (err9g2 x μ t c s r) := by
  simpa only [one_mul] using small9g2At h h.whole

#print axioms err9g2
#print axioms small9g2

def err9g3 (x : Upper.Raw K) (μ t c s r : K) :=
  -((μ*x.f)*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(1/4))
    -(μ*x.f)*(μ^2*r)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(1/2)
    -(μ*x.g)*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(1/4)
    -(μ*x.g)*(μ^2*s)*x.z*x.y 30*(μ^2*t)*(1/4)
    -(μ^2*r)*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(1/2)
    -x.a*x.a*x.b*(μ^3*c)*(μ*x.d)*(μ*x.d)*(780)
    +x.a*x.a*x.b*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(4076)
    -x.a*x.a*x.b*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(3776)
    +x.a*x.a*x.b*(μ*x.d)*(μ^2*t)*(μ^2*t)*(252)
    +x.a*x.a*(μ*x.g)*(μ^3*c)*(μ*x.d)*(6)
    -x.a*x.a*(μ*x.g)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(697/3)
    +x.a*x.a*(μ*x.g)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(84)
    -x.a*x.a*(μ*x.g)*(μ^2*t)*(μ^2*t)*(15)
    +x.a*x.a*(μ^2*r)*(μ^3*c)*(6)
    -x.a*x.a*(μ^2*r)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(194)
    +x.a*x.a*(μ^2*r)*(μ*x.d)*(μ^2*t)*(18)
    +x.a*x.b*(μ*x.f)*(μ^3*c)*(μ*x.d)*(80)
    -x.a*x.b*(μ*x.f)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(546)
    +x.a*x.b*(μ*x.f)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(388)
    -x.a*x.b*(μ*x.f)*(μ^2*t)*(μ^2*t)*(6)
    +x.a*x.b*(μ^2*s)*(μ^3*c)*(12)
    -x.a*x.b*(μ^2*s)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(496)
    +x.a*x.b*(μ^2*s)*(μ*x.d)*(μ^2*t)*(240)
    -x.a*(μ*x.e)*(μ^3*c)*(μ*x.d)*(10)

theorem small9g3At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*B) (err9g3 x μ t c s r) := by
  have x0 := (((h.f).mul h.g).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h0 : v (1/4:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 4 (by decide) (by decide)
  have x1 := (((h.f).mul h.r).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h1 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 2 (by decide) (by decide)
  have x2 := (((h.g).mul h.s).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have x3 := (((h.r).mul h.s).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have x4 := (((h.a).mul h.a).mul h.b).tiny w.b21 (by ac_rfl)
  have h2 : v 780≤1 := by simpa only [Nat.cast_ofNat] using (h.num 780 (by decide)).le
  have h3 : v 4076≤1 := by simpa only [Nat.cast_ofNat] using (h.num 4076 (by decide)).le
  have h4 : v 3776≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3776 (by decide)).le
  have h5 : v 252≤1 := by simpa only [Nat.cast_ofNat] using (h.num 252 (by decide)).le
  have x5 := (((h.a).mul h.a).mul h.g).tiny w.b21 (by ac_rfl)
  have h6 : v 6≤1 := by simpa only [Nat.cast_ofNat] using (h.num 6 (by decide)).le
  have h7 : v (697/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 697 3 (by decide) (by decide)
  have h8 : v 84≤1 := by simpa only [Nat.cast_ofNat] using (h.num 84 (by decide)).le
  have h9 : v 15≤1 := by simpa only [Nat.cast_ofNat] using (h.num 15 (by decide)).le
  have x6 := (((h.a).mul h.a).mul h.r).tiny w.b21 (by ac_rfl)
  have h10 : v 194≤1 := by simpa only [Nat.cast_ofNat] using (h.num 194 (by decide)).le
  have h11 : v 18≤1 := by simpa only [Nat.cast_ofNat] using (h.num 18 (by decide)).le
  have x7 := (((h.a).mul h.b).mul h.f).tiny w.b21 (by ac_rfl)
  have h12 : v 80≤1 := by simpa only [Nat.cast_ofNat] using (h.num 80 (by decide)).le
  have h13 : v 546≤1 := by simpa only [Nat.cast_ofNat] using (h.num 546 (by decide)).le
  have h14 : v 388≤1 := by simpa only [Nat.cast_ofNat] using (h.num 388 (by decide)).le
  have x8 := (((h.a).mul h.b).mul h.s).tiny w.b21 (by ac_rfl)
  have h15 : v 12≤1 := by simpa only [Nat.cast_ofNat] using (h.num 12 (by decide)).le
  have h16 : v 496≤1 := by simpa only [Nat.cast_ofNat] using (h.num 496 (by decide)).le
  have h17 : v 240≤1 := by simpa only [Nat.cast_ofNat] using (h.num 240 (by decide)).le
  have x9 := ((h.a).mul h.e).tiny w.b21 (by ac_rfl)
  have h18 : v 10≤1 := by simpa only [Nat.cast_ofNat] using (h.num 10 (by decide)).le
  unfold err9g3
  exact ((((((((((((((((((((((((((((x0).right (h.label 30)).right h.d).right h.t).right h0).neg).sub
    (((((x1).right (h.label 30)).right h.d).right h.d).right h1)).sub
    (((((x2).right (h.label 30)).right h.d).right h.d).right h0)).sub
    ((((x2).right (h.label 30)).right h.t).right h0)).sub
    ((((x3).right (h.label 30)).right h.d).right h1)).sub
    (((((x4).right h.c).right h.d).right h.d).right h2)).add
    (((((((x4).right h.d).right h.d).right h.d).right h.d).right h.d).right h3)).sub
    ((((((x4).right h.d).right h.d).right h.d).right h.t).right h4)).add
    (((((x4).right h.d).right h.t).right h.t).right h5)).add
    ((((x5).right h.c).right h.d).right h6)).sub
    ((((((x5).right h.d).right h.d).right h.d).right h.d).right h7)).add
    (((((x5).right h.d).right h.d).right h.t).right h8)).sub
    ((((x5).right h.t).right h.t).right h9)).add
    (((x6).right h.c).right h6)).sub
    (((((x6).right h.d).right h.d).right h.d).right h10)).add
    ((((x6).right h.d).right h.t).right h11)).add
    ((((x7).right h.c).right h.d).right h12)).sub
    ((((((x7).right h.d).right h.d).right h.d).right h.d).right h13)).add
    (((((x7).right h.d).right h.d).right h.t).right h14)).sub
    ((((x7).right h.t).right h.t).right h6)).add
    (((x8).right h.c).right h15)).sub
    (((((x8).right h.d).right h.d).right h.d).right h16)).add
    ((((x8).right h.d).right h.t).right h17)).sub
    ((((x9).right h.c).right h.d).right h18)

#print axioms small9g3At

theorem small9g3 (h : Radius v μ A B x t c s r) :
    Tiny v μ B (err9g3 x μ t c s r) := by
  simpa only [one_mul] using small9g3At h h.whole

#print axioms err9g3
#print axioms small9g3

def err9g4 (x : Upper.Raw K) (μ t c s r : K) :=
  x.a*(μ*x.e)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(59/2)
    -x.a*(μ*x.e)*(μ*x.d)*(μ*x.d)*(μ^2*t)*(51)
    +x.a*(μ*x.e)*(μ^2*t)*(μ^2*t)*(9/2)
    +x.a*(μ*x.f)*(μ*x.g)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(266/9)
    -x.a*(μ*x.f)*(μ*x.g)*(μ*x.d)*(μ^2*t)*(6)
    +x.a*(μ*x.f)*(μ^2*r)*(μ*x.d)*(μ*x.d)*(28)
    +x.a*(μ*x.g)*(μ^2*s)*(μ*x.d)*(μ*x.d)*(34)
    -x.a*(μ*x.g)*(μ^2*s)*(μ^2*t)*(6)
    +x.a*(μ^2*r)*(μ^2*s)*(μ*x.d)*(20)
    -x.b*(μ*x.f)*(μ*x.f)*(μ^3*c)*(5/3)
    +x.b*(μ*x.f)*(μ*x.f)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(160/9)
    -x.b*(μ*x.f)*(μ*x.f)*(μ*x.d)*(μ^2*t)*(10)
    +x.b*(μ*x.f)*(μ^2*s)*(μ*x.d)*(μ*x.d)*(30)
    -x.b*(μ*x.f)*(μ^2*s)*(μ^2*t)*(10)
    +x.b*(μ^2*s)*(μ^2*s)*(μ*x.d)*(6)
    +(μ*x.e)*(μ*x.f)*(μ^3*c)*(2/3)
    -(μ*x.e)*(μ*x.f)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(7/3)
    +(μ*x.e)*(μ*x.f)*(μ*x.d)*(μ^2*t)*(3)
    -(μ*x.e)*(μ^2*s)*(μ*x.d)*(μ*x.d)*(3)
    +(μ*x.e)*(μ^2*s)*(μ^2*t)*(3)
    -(μ*x.f)*(μ*x.f)*(μ*x.g)*(μ*x.d)*(μ*x.d)*(8/9)
    +(μ*x.f)*(μ*x.f)*(μ*x.g)*(μ^2*t)*(2/9)
    -(μ*x.f)*(μ*x.f)*(μ^2*r)*(μ*x.d)
    -(μ*x.f)*(μ*x.g)*(μ^2*s)*(μ*x.d)*(2)

theorem small9g4At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*B) (err9g4 x μ t c s r) := by
  have x0 := ((h.a).mul h.e).tiny w.b21 (by ac_rfl)
  have h0 : v (59/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 59 2 (by decide) (by decide)
  have h1 : v 51≤1 := by simpa only [Nat.cast_ofNat] using (h.num 51 (by decide)).le
  have h2 : v (9/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 9 2 (by decide) (by decide)
  have x1 := (((h.a).mul h.f).mul h.g).tiny w.b21 (by ac_rfl)
  have h3 : v (266/9:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 266 9 (by decide) (by decide)
  have h4 : v 6≤1 := by simpa only [Nat.cast_ofNat] using (h.num 6 (by decide)).le
  have x2 := (((h.a).mul h.f).mul h.r).tiny w.b21 (by ac_rfl)
  have h5 : v 28≤1 := by simpa only [Nat.cast_ofNat] using (h.num 28 (by decide)).le
  have x3 := (((h.a).mul h.g).mul h.s).tiny w.b21 (by ac_rfl)
  have h6 : v 34≤1 := by simpa only [Nat.cast_ofNat] using (h.num 34 (by decide)).le
  have x4 := (((h.a).mul h.r).mul h.s).tiny w.b21 (by ac_rfl)
  have h7 : v 20≤1 := by simpa only [Nat.cast_ofNat] using (h.num 20 (by decide)).le
  have x5 := (((h.b).mul h.f).mul h.f).tiny w.b21 (by ac_rfl)
  have h8 : v (5/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 3 (by decide) (by decide)
  have h9 : v (160/9:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 160 9 (by decide) (by decide)
  have h10 : v 10≤1 := by simpa only [Nat.cast_ofNat] using (h.num 10 (by decide)).le
  have x6 := (((h.b).mul h.f).mul h.s).tiny w.b21 (by ac_rfl)
  have h11 : v 30≤1 := by simpa only [Nat.cast_ofNat] using (h.num 30 (by decide)).le
  have x7 := (((h.b).mul h.s).mul h.s).tiny w.b21 (by ac_rfl)
  have x8 := ((h.e).mul h.f).tiny w.b21 (by ac_rfl)
  have h12 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have h13 : v (7/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 3 (by decide) (by decide)
  have h14 : v 3≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3 (by decide)).le
  have x9 := ((h.e).mul h.s).tiny w.b21 (by ac_rfl)
  have x10 := (((h.f).mul h.f).mul h.g).tiny w.b21 (by ac_rfl)
  have h15 : v (8/9:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 8 9 (by decide) (by decide)
  have h16 : v (2/9:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2 9 (by decide) (by decide)
  have x11 := (((h.f).mul h.f).mul h.r).tiny w.b21 (by ac_rfl)
  have x12 := (((h.f).mul h.g).mul h.s).tiny w.b21 (by ac_rfl)
  have h17 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  unfold err9g4
  exact ((((((((((((((((((((((((((((x0).right h.d).right h.d).right h.d).right h.d).right h0).sub
    (((((x0).right h.d).right h.d).right h.t).right h1)).add
    ((((x0).right h.t).right h.t).right h2)).add
    (((((x1).right h.d).right h.d).right h.d).right h3)).sub
    ((((x1).right h.d).right h.t).right h4)).add
    ((((x2).right h.d).right h.d).right h5)).add
    ((((x3).right h.d).right h.d).right h6)).sub
    (((x3).right h.t).right h4)).add
    (((x4).right h.d).right h7)).sub
    (((x5).right h.c).right h8)).add
    (((((x5).right h.d).right h.d).right h.d).right h9)).sub
    ((((x5).right h.d).right h.t).right h10)).add
    ((((x6).right h.d).right h.d).right h11)).sub
    (((x6).right h.t).right h10)).add
    (((x7).right h.d).right h4)).add
    (((x8).right h.c).right h12)).sub
    (((((x8).right h.d).right h.d).right h.d).right h13)).add
    ((((x8).right h.d).right h.t).right h14)).sub
    ((((x9).right h.d).right h.d).right h14)).add
    (((x9).right h.t).right h14)).sub
    ((((x10).right h.d).right h.d).right h15)).add
    (((x10).right h.t).right h16)).sub
    ((x11).right h.d)).sub
    (((x12).right h.d).right h17)

#print axioms small9g4At

theorem small9g4 (h : Radius v μ A B x t c s r) :
    Tiny v μ B (err9g4 x μ t c s r) := by
  simpa only [one_mul] using small9g4At h h.whole

#print axioms err9g4
#print axioms small9g4

def err9g5 (x : Upper.Raw K) (μ _t _c s r : K) :=
  -((μ*x.f)*(μ^2*r)*(μ^2*s)*(4/3))
    -(μ*x.g)*(μ^2*s)*(μ^2*s)

theorem small9g5At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*B) (err9g5 x μ t c s r) := by
  have x0 := (((h.f).mul h.r).mul h.s).tiny w.b21 (by ac_rfl)
  have h0 : v (4/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have x1 := (((h.g).mul h.s).mul h.s).tiny w.b21 (by ac_rfl)
  unfold err9g5
  exact (((x0).right h0).neg).sub
    (x1)

#print axioms small9g5At

theorem small9g5 (h : Radius v μ A B x t c s r) :
    Tiny v μ B (err9g5 x μ t c s r) := by
  simpa only [one_mul] using small9g5At h h.whole

#print axioms err9g5
#print axioms small9g5
def keep9 (x : Upper.Raw K) (μ t c s _r : K) :=
  - 7/8*x.y 29*x.y 28*(μ^3*c)*(μ*x.d)^2- 7/24*x.y 29*x.y 28*(μ*x.d)^5
      - 7/6*x.y 29*x.y 28*(μ*x.d)^3*(μ^2*t)- 7/8*x.y 29*x.y 28*(μ*x.d)*(μ^2*t)^2
      - 15/2*x.y 29*x.a^2*(μ^3*c)*(μ*x.d)^2+27/2*x.y 29*x.a^2*(μ*x.d)^5
      - 15/2*x.y 29*x.a^2*(μ*x.d)*(μ^2*t)^2+1/2*x.y 29*x.a*(μ^3*c)*(μ^2*s)
      - 7/4*x.y 29*x.a*(μ*x.d)^4*(μ*x.f)- 4*x.y 29*x.a*(μ*x.d)^3*(μ^2*s)
      - 7/2*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)*(μ^2*t)+3/4*x.y 29*x.a*(μ*x.f)*(μ^2*t)^2
      +1/24*x.y 29*(μ^3*c)*(μ*x.f)^2+1/18*x.y 29*(μ*x.d)^3*(μ*x.f)^2
      +1/4*x.y 29*(μ*x.d)^2*(μ*x.f)*(μ^2*s)+1/4*x.y 29*(μ*x.d)*(μ*x.f)^2*(μ^2*t)
      +1/4*x.y 29*(μ*x.d)*(μ^2*s)^2+1/4*x.y 29*(μ*x.f)*(μ^2*s)*(μ^2*t)+x.y 25*(μ^3*c)*(μ*x.d)^2
      +1/3*x.y 25*(μ*x.d)^5+4/3*x.y 25*(μ*x.d)^3*(μ^2*t)+x.y 25*(μ*x.d)*(μ^2*t)^2

theorem filter9At [CharZero K] {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*B) (corr9 x μ t c s r-keep9 x μ t c s r) := by
  rw [show corr9 x μ t c s r-keep9 x μ t c s r=
      err9g0 x μ t c s r+err9g1 x μ t c s r+err9g2 x μ t c s r+err9g3 x μ t c s r+err9g4 x μ t c s r+err9g5 x μ t c s r by
        unfold corr9 keep9 err9g0 err9g1 err9g2 err9g3 err9g4 err9g5
        ring]
  exact (((((small9g0At h w).add (small9g1At h w)).add (small9g2At h w)).add (small9g3At h w)).add (small9g4At h w)).add (small9g5At h w)

#print axioms filter9At

theorem filter9 [CharZero K] (h : Radius v μ A B x t c s r) :
    Tiny v μ B (corr9 x μ t c s r-keep9 x μ t c s r) := by
  simpa only [one_mul] using filter9At h h.whole

#print axioms keep9
#print axioms filter9

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
