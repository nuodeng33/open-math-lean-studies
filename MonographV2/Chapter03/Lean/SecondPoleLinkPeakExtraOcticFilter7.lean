import SecondPoleLinkPeakExtraOcticNarrow
import SecondPoleLinkPeakExtraOcticRow7

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 19000000
set_option maxRecDepth 50000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}
variable {A B : Γ}
def err7g0 (x : Upper.Raw K) (μ t c _s r : K) :=
  x.b*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ^3*c)*(μ*x.d)*(35/64)
    -x.b*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(245/128)
    +x.b*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ^2*t)*(μ^2*t)*(35/128)
    +(μ*x.g)*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(35/288)
    +(μ*x.g)*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*(35/192)
    +(μ^2*r)*x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(35/128)
    +x.z*x.y 30*x.y 30*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)*x.z*x.z*(203/512)
    +x.z*x.y 30*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(539/3072)
    +x.z*x.y 30*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ^2*t)*x.z*x.z*(21/128)
    +x.z*x.y 30*x.y 30*x.y 30*x.y 29*(μ^2*t)*(μ^2*t)*x.z*x.z*(203/1024)
    -x.z*x.y 30*x.y 30*x.y 27*(μ^3*c)*(μ*x.d)*x.z*x.z*(27/64)
    -x.z*x.y 30*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(71/384)
    -x.z*x.y 30*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ^2*t)*x.z*x.z*(5/32)
    -x.z*x.y 30*x.y 30*x.y 27*(μ^2*t)*(μ^2*t)*x.z*x.z*(27/128)
    -x.z*x.y 30*x.y 29*x.y 28*(μ^3*c)*(μ*x.d)*(21/32)
    -x.z*x.y 30*x.y 29*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(21/64)
    +x.z*x.y 30*x.y 29*x.y 28*(μ*x.d)*(μ*x.d)*(μ^2*t)*(7/32)
    -x.z*x.y 30*x.y 29*x.y 28*(μ^2*t)*(μ^2*t)*(21/64)
    +x.z*x.y 30*x.y 25*(μ^3*c)*(μ*x.d)*(3/4)
    +x.z*x.y 30*x.y 25*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(3/8)
    +x.z*x.y 30*x.y 25*(μ*x.d)*(μ*x.d)*(μ^2*t)*(3/4)
    +x.z*x.y 30*x.y 25*(μ^2*t)*(μ^2*t)*(3/8)
    +x.z*x.y 29*x.y 26*(μ^3*c)*(μ*x.d)*(3/4)
    +x.z*x.y 29*x.y 26*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(3/8)

theorem small7g0At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*(A*B)) (err7g0 x μ t c s r) := by
  have x0 := ((((w.b).mul (Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny (w.c03 h.cond) (by ac_rfl)
  have h0 : v (35/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 64 (by decide) (by decide)
  have h1 : v (245/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 245 128 (by decide) (by decide)
  have h2 : v (35/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 128 (by decide) (by decide)
  have x1 := ((((h.g).mul (Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.c03 (by ac_rfl)
  have h3 : v (35/288:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 288 (by decide) (by decide)
  have h4 : v (35/192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 192 (by decide) (by decide)
  have x2 := ((((h.r).mul (Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.c03 (by ac_rfl)
  have x3 := ((Radius.z v x)).tiny w.c1 (by ac_rfl)
  have h5 : v (203/512:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 203 512 (by decide) (by decide)
  have h6 : v (539/3072:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 539 3072 (by decide) (by decide)
  have h7 : v (21/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 128 (by decide) (by decide)
  have h8 : v (203/1024:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 203 1024 (by decide) (by decide)
  have h9 : v (27/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 27 64 (by decide) (by decide)
  have h10 : v (71/384:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 71 384 (by decide) (by decide)
  have h11 : v (5/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 32 (by decide) (by decide)
  have h12 : v (27/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 27 128 (by decide) (by decide)
  have h13 : v (21/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  have h14 : v (21/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 64 (by decide) (by decide)
  have h15 : v (7/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 32 (by decide) (by decide)
  have h16 : v (3/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have h17 : v (3/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 8 (by decide) (by decide)
  unfold err7g0
  exact (((((((((((((((((((((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.c).right h.d).right h0).sub
    (((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h1)).add
    (((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h.t).right h.t).right h2)).add
    ((((((((x1).right (h.label 30)).right (h.label 30)).right (h.label 30)).shrink w.d w.pos).right h.d).right h.d).right h3)).add
    (((((((x1).right (h.label 30)).right (h.label 30)).right (h.label 30)).shrink w.d w.pos).right h.t).right h4)).add
    (((((((x2).right (h.label 30)).right (h.label 30)).right (h.label 30)).shrink w.d w.pos).right h.d).right h2)).add
    ((((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.c).right h.d).right h.cond.label.le).right h.cond.label.le).right h5)).add
    ((((((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h6)).add
    (((((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h7)).add
    ((((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.t).right h.t).right h.cond.label.le).right h.cond.label.le).right h8)).sub
    (((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.c).right h.d).right h.cond.label.le).right h.cond.label.le).right h9)).sub
    (((((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h10)).sub
    ((((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h11)).sub
    (((((((((x3).right (h.label 30)).right (h.label 30)).right (h.label 27)).right h.t).right h.t).right h.cond.label.le).right h.cond.label.le).right h12)).sub
    (((((((x3).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.c).right h.d).right h13)).sub
    (((((((((x3).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.d).right h.d).right h.d).right h.d).right h14)).add
    ((((((((x3).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.d).right h.d).right h.t).right h15)).sub
    (((((((x3).right (h.label 30)).right (h.label 29)).right (h.label 28)).right h.t).right h.t).right h14)).add
    ((((((x3).right (h.label 30)).right (h.label 25)).right h.c).right h.d).right h16)).add
    ((((((((x3).right (h.label 30)).right (h.label 25)).right h.d).right h.d).right h.d).right h.d).right h17)).add
    (((((((x3).right (h.label 30)).right (h.label 25)).right h.d).right h.d).right h.t).right h16)).add
    ((((((x3).right (h.label 30)).right (h.label 25)).right h.t).right h.t).right h17)).add
    ((((((x3).right (h.label 29)).right (h.label 26)).right h.c).right h.d).right h16)).add
    ((((((((x3).right (h.label 29)).right (h.label 26)).right h.d).right h.d).right h.d).right h.d).right h17)

#print axioms small7g0At

theorem small7g0 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err7g0 x μ t c s r) := by
  simpa only [one_mul] using small7g0At h h.whole

#print axioms err7g0
#print axioms small7g0

def err7g1 (x : Upper.Raw K) (μ t c _s r : K) :=
  x.z*x.y 29*x.y 26*(μ*x.d)*(μ*x.d)*(μ^2*t)*(3/4)
    +x.z*x.y 29*x.y 26*(μ^2*t)*(μ^2*t)*(3/8)
    -x.z*x.y 28*x.y 27*(μ*x.d)*(μ*x.d)*(μ^2*t)
    -x.z*x.y 23*(μ^3*c)*(μ*x.d)
    -x.z*x.y 23*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/2)
    -x.z*x.y 23*(μ*x.d)*(μ*x.d)*(μ^2*t)
    -x.z*x.y 23*(μ^2*t)*(μ^2*t)*(1/2)
    +x.a*x.b*x.y 30*x.y 30*(μ^3*c)*(μ*x.d)*x.z*x.z*(225/8)
    -x.a*x.b*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(1965/16)
    +x.a*x.b*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*x.z*x.z*(15/4)
    +x.a*x.b*x.y 30*x.y 30*(μ^2*t)*(μ^2*t)*x.z*x.z*(225/16)
    -x.a*x.b*x.y 28*(μ^3*c)*(μ*x.d)*(90)
    +x.a*x.b*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(435)
    -x.a*x.b*x.y 28*(μ*x.d)*(μ*x.d)*(μ^2*t)*(30)
    -x.a*x.b*x.y 28*(μ^2*t)*(μ^2*t)*(45)
    +x.a*(μ*x.g)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(341/48)
    +x.a*(μ*x.g)*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*x.z*x.z*(87/16)
    -x.a*(μ*x.g)*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(74/3)
    -x.a*(μ*x.g)*x.y 28*(μ*x.d)*(μ^2*t)*(18)
    +x.a*(μ^2*r)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*x.z*x.z*(99/8)
    -x.a*(μ^2*r)*x.y 28*(μ*x.d)*(μ*x.d)*(39)
    +x.b*(μ*x.f)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(341/48)
    +x.b*(μ*x.f)*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*x.z*x.z*(87/16)
    -x.b*(μ*x.f)*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(74/3)

theorem small7g1At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*(A*B)) (err7g1 x μ t c s r) := by
  have x0 := ((Radius.z v x)).tiny w.c1 (by ac_rfl)
  have h0 : v (3/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have h1 : v (3/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 8 (by decide) (by decide)
  have h2 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 2 (by decide) (by decide)
  have x1 := ((h.a).mul h.b).tiny w.c11 (by ac_rfl)
  have h3 : v (225/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 225 8 (by decide) (by decide)
  have h4 : v (1965/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 1965 16 (by decide) (by decide)
  have h5 : v (15/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 15 4 (by decide) (by decide)
  have h6 : v (225/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 225 16 (by decide) (by decide)
  have h7 : v 90≤1 := by simpa only [Nat.cast_ofNat] using (h.num 90 (by decide)).le
  have h8 : v 435≤1 := by simpa only [Nat.cast_ofNat] using (h.num 435 (by decide)).le
  have h9 : v 30≤1 := by simpa only [Nat.cast_ofNat] using (h.num 30 (by decide)).le
  have h10 : v 45≤1 := by simpa only [Nat.cast_ofNat] using (h.num 45 (by decide)).le
  have x2 := ((h.a).mul h.g).tiny w.c11 (by ac_rfl)
  have h11 : v (341/48:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 341 48 (by decide) (by decide)
  have h12 : v (87/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 87 16 (by decide) (by decide)
  have h13 : v (74/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 74 3 (by decide) (by decide)
  have h14 : v 18≤1 := by simpa only [Nat.cast_ofNat] using (h.num 18 (by decide)).le
  have x3 := ((h.a).mul h.r).tiny w.c11 (by ac_rfl)
  have h15 : v (99/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 99 8 (by decide) (by decide)
  have h16 : v 39≤1 := by simpa only [Nat.cast_ofNat] using (h.num 39 (by decide)).le
  have x4 := ((h.b).mul h.f).tiny w.c11 (by ac_rfl)
  unfold err7g1
  exact (((((((((((((((((((((((((((((x0).right (h.label 29)).right (h.label 26)).right h.d).right h.d).right h.t).right h0).add
    ((((((x0).right (h.label 29)).right (h.label 26)).right h.t).right h.t).right h1)).sub
    ((((((x0).right (h.label 28)).right (h.label 27)).right h.d).right h.d).right h.t)).sub
    ((((x0).right (h.label 23)).right h.c).right h.d)).sub
    (((((((x0).right (h.label 23)).right h.d).right h.d).right h.d).right h.d).right h2)).sub
    (((((x0).right (h.label 23)).right h.d).right h.d).right h.t)).sub
    (((((x0).right (h.label 23)).right h.t).right h.t).right h2)).add
    ((((((((x1).right (h.label 30)).right (h.label 30)).right h.c).right h.d).right h.cond.label.le).right h.cond.label.le).right h3)).sub
    ((((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h4)).add
    (((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h5)).add
    ((((((((x1).right (h.label 30)).right (h.label 30)).right h.t).right h.t).right h.cond.label.le).right h.cond.label.le).right h6)).sub
    (((((x1).right (h.label 28)).right h.c).right h.d).right h7)).add
    (((((((x1).right (h.label 28)).right h.d).right h.d).right h.d).right h.d).right h8)).sub
    ((((((x1).right (h.label 28)).right h.d).right h.d).right h.t).right h9)).sub
    (((((x1).right (h.label 28)).right h.t).right h.t).right h10)).add
    (((((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h11)).add
    ((((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h12)).sub
    ((((((x2).right (h.label 28)).right h.d).right h.d).right h.d).right h13)).sub
    (((((x2).right (h.label 28)).right h.d).right h.t).right h14)).add
    ((((((((x3).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h15)).sub
    (((((x3).right (h.label 28)).right h.d).right h.d).right h16)).add
    (((((((((x4).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h11)).add
    ((((((((x4).right (h.label 30)).right (h.label 30)).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h12)).sub
    ((((((x4).right (h.label 28)).right h.d).right h.d).right h.d).right h13)

#print axioms small7g1At

theorem small7g1 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err7g1 x μ t c s r) := by
  simpa only [one_mul] using small7g1At h h.whole

#print axioms err7g1
#print axioms small7g1

def err7g2 (x : Upper.Raw K) (μ t c s r : K) :=
  -(x.b*(μ*x.f)*x.y 28*(μ*x.d)*(μ^2*t)*(18))
    +x.b*(μ^2*s)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*x.z*x.z*(99/8)
    -x.b*(μ^2*s)*x.y 28*(μ*x.d)*(μ*x.d)*(39)
    +(μ*x.e)*x.y 30*x.y 30*(μ^3*c)*x.z*x.z*(25/64)
    +(μ*x.e)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*x.z*x.z*(17/64)
    +(μ*x.e)*x.y 30*x.y 30*(μ*x.d)*(μ^2*t)*x.z*x.z*(63/64)
    -(μ*x.e)*x.y 28*(μ^3*c)
    -(μ*x.e)*x.y 28*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1/2)
    -(μ*x.e)*x.y 28*(μ*x.d)*(μ^2*t)*(3)
    -(μ*x.f)*(μ*x.g)*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*x.z*x.z*(19/48)
    -(μ*x.f)*(μ*x.g)*x.y 30*x.y 30*(μ^2*t)*x.z*x.z*(35/96)
    +(μ*x.f)*(μ*x.g)*x.y 28*(μ*x.d)*(μ*x.d)*(4/3)
    +(μ*x.f)*(μ*x.g)*x.y 28*(μ^2*t)*(4/3)
    -(μ*x.f)*(μ^2*r)*x.y 30*x.y 30*(μ*x.d)*x.z*x.z*(21/32)
    +(μ*x.f)*(μ^2*r)*x.y 28*(μ*x.d)*(2)
    -(μ*x.g)*(μ^2*s)*x.y 30*x.y 30*(μ*x.d)*x.z*x.z*(21/32)
    +(μ*x.g)*(μ^2*s)*x.y 28*(μ*x.d)*(2)
    -(μ^2*r)*(μ^2*s)*x.y 30*x.y 30*x.z*x.z*(25/32)
    +(μ^2*r)*(μ^2*s)*x.y 28*(2)
    +x.a*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)*(133/64)
    -x.a*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(1925/384)
    +x.a*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ^2*t)*(7/16)
    +x.a*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ^2*t)*(μ^2*t)*(133/128)
    -x.a*x.z*x.z*x.y 30*x.y 27*(μ^3*c)*(μ*x.d)*(9/4)

theorem small7g2At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*(A*B)) (err7g2 x μ t c s r) := by
  have x0 := ((h.b).mul h.f).tiny w.c11 (by ac_rfl)
  have h0 : v 18≤1 := by simpa only [Nat.cast_ofNat] using (h.num 18 (by decide)).le
  have x1 := ((h.b).mul h.s).tiny w.c11 (by ac_rfl)
  have h1 : v (99/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 99 8 (by decide) (by decide)
  have h2 : v 39≤1 := by simpa only [Nat.cast_ofNat] using (h.num 39 (by decide)).le
  have x2 := (h.e).tiny w.c11 (by ac_rfl)
  have h3 : v (25/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 25 64 (by decide) (by decide)
  have h4 : v (17/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 17 64 (by decide) (by decide)
  have h5 : v (63/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 63 64 (by decide) (by decide)
  have h6 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 2 (by decide) (by decide)
  have h7 : v 3≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3 (by decide)).le
  have x3 := ((h.f).mul h.g).tiny w.c11 (by ac_rfl)
  have h8 : v (19/48:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 19 48 (by decide) (by decide)
  have h9 : v (35/96:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 96 (by decide) (by decide)
  have h10 : v (4/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have x4 := ((h.f).mul h.r).tiny w.c11 (by ac_rfl)
  have h11 : v (21/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  have h12 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have x5 := ((h.g).mul h.s).tiny w.c11 (by ac_rfl)
  have x6 := ((h.r).mul h.s).tiny w.c11 (by ac_rfl)
  have h13 : v (25/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 25 32 (by decide) (by decide)
  have x7 := (((h.a).mul (Radius.z v x)).mul (Radius.z v x)).tiny w.c12 (by ac_rfl)
  have h14 : v (133/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 133 64 (by decide) (by decide)
  have h15 : v (1925/384:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 1925 384 (by decide) (by decide)
  have h16 : v (7/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 16 (by decide) (by decide)
  have h17 : v (133/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 133 128 (by decide) (by decide)
  have h18 : v (9/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 9 4 (by decide) (by decide)
  unfold err7g2
  exact ((((((((((((((((((((((((((((x0).right (h.label 28)).right h.d).right h.t).right h0).neg).add
    ((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h1)).sub
    (((((x1).right (h.label 28)).right h.d).right h.d).right h2)).add
    (((((((x2).right (h.label 30)).right (h.label 30)).right h.c).right h.cond.label.le).right h.cond.label.le).right h3)).add
    (((((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h4)).add
    ((((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.t).right h.cond.label.le).right h.cond.label.le).right h5)).sub
    (((x2).right (h.label 28)).right h.c)).sub
    ((((((x2).right (h.label 28)).right h.d).right h.d).right h.d).right h6)).sub
    (((((x2).right (h.label 28)).right h.d).right h.t).right h7)).sub
    ((((((((x3).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h8)).sub
    (((((((x3).right (h.label 30)).right (h.label 30)).right h.t).right h.cond.label.le).right h.cond.label.le).right h9)).add
    (((((x3).right (h.label 28)).right h.d).right h.d).right h10)).add
    ((((x3).right (h.label 28)).right h.t).right h10)).sub
    (((((((x4).right (h.label 30)).right (h.label 30)).right h.d).right h.cond.label.le).right h.cond.label.le).right h11)).add
    ((((x4).right (h.label 28)).right h.d).right h12)).sub
    (((((((x5).right (h.label 30)).right (h.label 30)).right h.d).right h.cond.label.le).right h.cond.label.le).right h11)).add
    ((((x5).right (h.label 28)).right h.d).right h12)).sub
    ((((((x6).right (h.label 30)).right (h.label 30)).right h.cond.label.le).right h.cond.label.le).right h13)).add
    (((x6).right (h.label 28)).right h12)).add
    (((((((x7).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.c).right h.d).right h14)).sub
    (((((((((x7).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.d).right h15)).add
    ((((((((x7).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.t).right h16)).add
    (((((((x7).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.t).right h.t).right h17)).sub
    ((((((x7).right (h.label 30)).right (h.label 27)).right h.c).right h.d).right h18)

#print axioms small7g2At

theorem small7g2 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err7g2 x μ t c s r) := by
  simpa only [one_mul] using small7g2At h h.whole

#print axioms err7g2
#print axioms small7g2

def err7g3 (x : Upper.Raw K) (μ t c s _r : K) :=
  x.a*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(127/24)
    -x.a*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ^2*t)*(1/2)
    -x.a*x.z*x.z*x.y 30*x.y 27*(μ^2*t)*(μ^2*t)*(9/8)
    +(μ*x.f)*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(175/576)
    +(μ*x.f)*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ^2*t)*(119/192)
    -(μ*x.f)*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(23/72)
    -(μ*x.f)*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ^2*t)*(2/3)
    +(μ^2*s)*x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(105/128)
    -(μ^2*s)*x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(7/8)
    +x.a*x.a*x.z*x.y 30*x.y 29*(μ^3*c)*(μ*x.d)*(21/8)
    -x.a*x.a*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(2303/48)
    +x.a*x.a*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ^2*t)*(7/4)
    +x.a*x.a*x.z*x.y 30*x.y 29*(μ^2*t)*(μ^2*t)*(21/16)
    -x.a*x.a*x.z*x.y 27*(μ^3*c)*(μ*x.d)*(3)
    +x.a*x.a*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(329/6)
    -x.a*x.a*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ^2*t)*(2)
    -x.a*x.a*x.z*x.y 27*(μ^2*t)*(μ^2*t)*(3/2)
    +x.a*(μ*x.f)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(μ*x.d)*(553/72)
    +x.a*(μ*x.f)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ^2*t)*(7/6)
    -x.a*(μ*x.f)*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(μ*x.d)*(79/9)
    -x.a*(μ*x.f)*x.z*x.y 27*(μ*x.d)*(μ^2*t)*(4/3)
    +x.a*(μ^2*s)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(49/8)
    -x.a*(μ^2*s)*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(7)
    -(μ*x.f)*(μ*x.f)*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(7/24)

theorem small7g3At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*(A*B)) (err7g3 x μ t c s r) := by
  have x0 := (((h.a).mul (Radius.z v x)).mul (Radius.z v x)).tiny w.c12 (by ac_rfl)
  have h0 : v (127/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 127 24 (by decide) (by decide)
  have h1 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 2 (by decide) (by decide)
  have h2 : v (9/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 9 8 (by decide) (by decide)
  have x1 := (((h.f).mul (Radius.z v x)).mul (Radius.z v x)).tiny w.c12 (by ac_rfl)
  have h3 : v (175/576:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 175 576 (by decide) (by decide)
  have h4 : v (119/192:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 119 192 (by decide) (by decide)
  have h5 : v (23/72:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 23 72 (by decide) (by decide)
  have h6 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have x2 := (((h.s).mul (Radius.z v x)).mul (Radius.z v x)).tiny w.c12 (by ac_rfl)
  have h7 : v (105/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 105 128 (by decide) (by decide)
  have h8 : v (7/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 8 (by decide) (by decide)
  have x3 := (((h.a).mul h.a).mul (Radius.z v x)).tiny w.c21 (by ac_rfl)
  have h9 : v (21/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 8 (by decide) (by decide)
  have h10 : v (2303/48:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2303 48 (by decide) (by decide)
  have h11 : v (7/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  have h12 : v (21/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 16 (by decide) (by decide)
  have h13 : v 3≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3 (by decide)).le
  have h14 : v (329/6:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 329 6 (by decide) (by decide)
  have h15 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have h16 : v (3/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have x4 := (((h.a).mul h.f).mul (Radius.z v x)).tiny w.c21 (by ac_rfl)
  have h17 : v (553/72:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 553 72 (by decide) (by decide)
  have h18 : v (7/6:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 6 (by decide) (by decide)
  have h19 : v (79/9:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 79 9 (by decide) (by decide)
  have h20 : v (4/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 4 3 (by decide) (by decide)
  have x5 := (((h.a).mul h.s).mul (Radius.z v x)).tiny w.c21 (by ac_rfl)
  have h21 : v (49/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 49 8 (by decide) (by decide)
  have h22 : v 7≤1 := by simpa only [Nat.cast_ofNat] using (h.num 7 (by decide)).le
  have x6 := (((h.f).mul h.f).mul (Radius.z v x)).tiny w.c21 (by ac_rfl)
  have h23 : v (7/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 24 (by decide) (by decide)
  unfold err7g3
  exact ((((((((((((((((((((((((((((((x0).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.d).right h.d).right h0).sub
    (((((((x0).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.t).right h1)).sub
    ((((((x0).right (h.label 30)).right (h.label 27)).right h.t).right h.t).right h2)).add
    ((((((((x1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h3)).add
    (((((((x1).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.t).right h4)).sub
    (((((((x1).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h.d).right h5)).sub
    ((((((x1).right (h.label 30)).right (h.label 27)).right h.d).right h.t).right h6)).add
    (((((((x2).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h7)).sub
    ((((((x2).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h8)).add
    ((((((x3).right (h.label 30)).right (h.label 29)).right h.c).right h.d).right h9)).sub
    ((((((((x3).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h.d).right h10)).add
    (((((((x3).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.t).right h11)).add
    ((((((x3).right (h.label 30)).right (h.label 29)).right h.t).right h.t).right h12)).sub
    (((((x3).right (h.label 27)).right h.c).right h.d).right h13)).add
    (((((((x3).right (h.label 27)).right h.d).right h.d).right h.d).right h.d).right h14)).sub
    ((((((x3).right (h.label 27)).right h.d).right h.d).right h.t).right h15)).sub
    (((((x3).right (h.label 27)).right h.t).right h.t).right h16)).add
    (((((((x4).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h.d).right h17)).add
    ((((((x4).right (h.label 30)).right (h.label 29)).right h.d).right h.t).right h18)).sub
    ((((((x4).right (h.label 27)).right h.d).right h.d).right h.d).right h19)).sub
    (((((x4).right (h.label 27)).right h.d).right h.t).right h20)).add
    ((((((x5).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h21)).sub
    (((((x5).right (h.label 27)).right h.d).right h.d).right h22)).sub
    ((((((x6).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h23)

#print axioms small7g3At

theorem small7g3 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err7g3 x μ t c s r) := by
  simpa only [one_mul] using small7g3At h h.whole

#print axioms err7g3
#print axioms small7g3

def err7g4 (x : Upper.Raw K) (μ t c s r : K) :=
  -((μ*x.f)*(μ*x.f)*x.z*x.y 30*x.y 29*(μ^2*t)*(7/72))
    +(μ*x.f)*(μ*x.f)*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(1/3)
    +(μ*x.f)*(μ*x.f)*x.z*x.y 27*(μ^2*t)*(1/9)
    -(μ*x.f)*(μ^2*s)*x.z*x.y 30*x.y 29*(μ*x.d)*(7/12)
    +(μ*x.f)*(μ^2*s)*x.z*x.y 27*(μ*x.d)*(2/3)
    -x.a*x.a*x.b*x.z*x.y 30*(μ^3*c)*(μ*x.d)*(75)
    +x.a*x.a*x.b*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(585/2)
    +x.a*x.a*x.b*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ^2*t)*(90)
    -x.a*x.a*x.b*x.z*x.y 30*(μ^2*t)*(μ^2*t)*(75/2)
    -x.a*x.a*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(7)
    -x.a*x.a*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(22)
    -x.a*x.a*(μ^2*r)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(57/2)
    +x.a*x.b*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(8)
    -x.a*x.b*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(37)
    -x.a*x.b*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(36)
    -x.a*(μ*x.e)*x.z*x.y 30*(μ^3*c)*(3/4)
    +x.a*(μ*x.e)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(μ*x.d)*(3/4)
    -x.a*(μ*x.e)*x.z*x.y 30*(μ*x.d)*(μ^2*t)*(3/4)
    -x.a*(μ*x.f)*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(13/6)
    +x.a*(μ*x.f)*(μ*x.g)*x.z*x.y 30*(μ^2*t)*(2)
    +x.a*(μ*x.g)*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(1/2)
    +x.a*(μ^2*r)*(μ^2*s)*x.z*x.y 30*(3/2)
    -x.b*(μ*x.f)*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(7/4)
    +x.b*(μ*x.f)*(μ*x.f)*x.z*x.y 30*(μ^2*t)*(3/4)

theorem small7g4At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*(A*B)) (err7g4 x μ t c s r) := by
  have x0 := (((h.f).mul h.f).mul (Radius.z v x)).tiny w.c21 (by ac_rfl)
  have h0 : v (7/72:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 72 (by decide) (by decide)
  have h1 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 3 (by decide) (by decide)
  have h2 : v (1/9:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 9 (by decide) (by decide)
  have x1 := (((h.f).mul h.s).mul (Radius.z v x)).tiny w.c21 (by ac_rfl)
  have h3 : v (7/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have h4 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have x2 := ((((h.a).mul h.a).mul h.b).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h5 : v 75≤1 := by simpa only [Nat.cast_ofNat] using (h.num 75 (by decide)).le
  have h6 : v (585/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 585 2 (by decide) (by decide)
  have h7 : v 90≤1 := by simpa only [Nat.cast_ofNat] using (h.num 90 (by decide)).le
  have h8 : v (75/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 75 2 (by decide) (by decide)
  have x3 := ((((h.a).mul h.a).mul h.g).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h9 : v 7≤1 := by simpa only [Nat.cast_ofNat] using (h.num 7 (by decide)).le
  have h10 : v 22≤1 := by simpa only [Nat.cast_ofNat] using (h.num 22 (by decide)).le
  have x4 := ((((h.a).mul h.a).mul h.r).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h11 : v (57/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 57 2 (by decide) (by decide)
  have x5 := ((((h.a).mul h.b).mul h.f).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h12 : v 8≤1 := by simpa only [Nat.cast_ofNat] using (h.num 8 (by decide)).le
  have h13 : v 37≤1 := by simpa only [Nat.cast_ofNat] using (h.num 37 (by decide)).le
  have x6 := ((((h.a).mul h.b).mul h.s).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h14 : v 36≤1 := by simpa only [Nat.cast_ofNat] using (h.num 36 (by decide)).le
  have x7 := (((h.a).mul h.e).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h15 : v (3/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 4 (by decide) (by decide)
  have x8 := ((((h.a).mul h.f).mul h.g).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h16 : v (13/6:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 13 6 (by decide) (by decide)
  have h17 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have x9 := ((((h.a).mul h.g).mul h.s).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h18 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 2 (by decide) (by decide)
  have x10 := ((((h.a).mul h.r).mul h.s).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h19 : v (3/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 3 2 (by decide) (by decide)
  have x11 := ((((h.b).mul h.f).mul h.f).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h20 : v (7/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 4 (by decide) (by decide)
  unfold err7g4
  exact ((((((((((((((((((((((((((((x0).right (h.label 30)).right (h.label 29)).right h.t).right h0).neg).add
    (((((x0).right (h.label 27)).right h.d).right h.d).right h1)).add
    ((((x0).right (h.label 27)).right h.t).right h2)).sub
    (((((x1).right (h.label 30)).right (h.label 29)).right h.d).right h3)).add
    ((((x1).right (h.label 27)).right h.d).right h4)).sub
    (((((x2).right (h.label 30)).right h.c).right h.d).right h5)).add
    (((((((x2).right (h.label 30)).right h.d).right h.d).right h.d).right h.d).right h6)).add
    ((((((x2).right (h.label 30)).right h.d).right h.d).right h.t).right h7)).sub
    (((((x2).right (h.label 30)).right h.t).right h.t).right h8)).sub
    ((((((x3).right (h.label 30)).right h.d).right h.d).right h.d).right h9)).sub
    (((((x3).right (h.label 30)).right h.d).right h.t).right h10)).sub
    (((((x4).right (h.label 30)).right h.d).right h.d).right h11)).add
    ((((((x5).right (h.label 30)).right h.d).right h.d).right h.d).right h12)).sub
    (((((x5).right (h.label 30)).right h.d).right h.t).right h13)).sub
    (((((x6).right (h.label 30)).right h.d).right h.d).right h14)).sub
    ((((x7).right (h.label 30)).right h.c).right h15)).add
    ((((((x7).right (h.label 30)).right h.d).right h.d).right h.d).right h15)).sub
    (((((x7).right (h.label 30)).right h.d).right h.t).right h15)).sub
    (((((x8).right (h.label 30)).right h.d).right h.d).right h16)).add
    ((((x8).right (h.label 30)).right h.t).right h17)).add
    ((((x9).right (h.label 30)).right h.d).right h18)).add
    (((x10).right (h.label 30)).right h19)).sub
    (((((x11).right (h.label 30)).right h.d).right h.d).right h20)).add
    ((((x11).right (h.label 30)).right h.t).right h15)

#print axioms small7g4At

theorem small7g4 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err7g4 x μ t c s r) := by
  simpa only [one_mul] using small7g4At h h.whole

#print axioms err7g4
#print axioms small7g4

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
def err7g5 (x : Upper.Raw K) (μ t c s r : K) :=
  -(x.b*(μ*x.f)*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(1/2))
    +x.b*(μ^2*s)*(μ^2*s)*x.z*x.y 30*(1/4)
    -(μ*x.e)*(μ*x.f)*x.z*x.y 30*(μ^2*t)*(1/4)
    -(μ*x.e)*(μ^2*s)*x.z*x.y 30*(μ*x.d)*(1/4)
    +(μ*x.f)*(μ*x.f)*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(1/6)
    +(μ*x.f)*(μ*x.f)*(μ^2*r)*x.z*x.y 30*(1/8)
    +(μ*x.f)*(μ*x.g)*(μ^2*s)*x.z*x.y 30*(1/6)
    -x.a*x.a*x.a*x.b*(μ^3*c)*(μ*x.d)*(200)
    +x.a*x.a*x.a*x.b*(μ*x.d)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(5060)
    -x.a*x.a*x.a*x.b*(μ^2*t)*(μ^2*t)*(100)
    -x.a*x.a*x.a*(μ*x.g)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(436/9)
    -x.a*x.a*x.a*(μ*x.g)*(μ*x.d)*(μ^2*t)*(92/3)
    -x.a*x.a*x.a*(μ^2*r)*(μ*x.d)*(μ*x.d)*(64)
    -x.a*x.a*x.b*(μ*x.f)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(2132/3)
    -x.a*x.a*x.b*(μ*x.f)*(μ*x.d)*(μ^2*t)*(84)
    -x.a*x.a*x.b*(μ^2*s)*(μ*x.d)*(μ*x.d)*(744)
    -x.a*x.a*(μ*x.e)*(μ^3*c)*(3)
    +x.a*x.a*(μ*x.e)*(μ*x.d)*(μ*x.d)*(μ*x.d)*(97)
    -x.a*x.a*(μ*x.e)*(μ*x.d)*(μ^2*t)*(9)
    +x.a*x.a*(μ*x.f)*(μ*x.g)*(μ^2*t)*(2)
    -x.a*x.a*(μ*x.f)*(μ^2*r)*(μ*x.d)*(6)
    +x.a*x.a*(μ*x.g)*(μ^2*s)*(μ*x.d)*(6)
    +x.a*x.a*(μ^2*r)*(μ^2*s)*(6)
    +x.a*x.b*(μ*x.f)*(μ*x.f)*(μ*x.d)*(μ*x.d)*(32)

theorem small7g5At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*(A*B)) (err7g5 x μ t c s r) := by
  have x0 := ((((h.b).mul h.f).mul h.s).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h0 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 2 (by decide) (by decide)
  have x1 := ((((h.b).mul h.s).mul h.s).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h1 : v (1/4:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 4 (by decide) (by decide)
  have x2 := (((h.e).mul h.f).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have x3 := (((h.e).mul h.s).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have x4 := ((((h.f).mul h.f).mul h.g).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h2 : v (1/6:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 6 (by decide) (by decide)
  have x5 := ((((h.f).mul h.f).mul h.r).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have h3 : v (1/8:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 8 (by decide) (by decide)
  have x6 := ((((h.f).mul h.g).mul h.s).mul (Radius.z v x)).tiny w.c211 (by ac_rfl)
  have x7 := ((((h.a).mul h.a).mul h.a).mul h.b).tiny w.c31 (by ac_rfl)
  have h4 : v 200≤1 := by simpa only [Nat.cast_ofNat] using (h.num 200 (by decide)).le
  have h5 : v 5060≤1 := by simpa only [Nat.cast_ofNat] using (h.num 5060 (by decide)).le
  have h6 : v 100≤1 := by simpa only [Nat.cast_ofNat] using (h.num 100 (by decide)).le
  have x8 := ((((h.a).mul h.a).mul h.a).mul h.g).tiny w.c31 (by ac_rfl)
  have h7 : v (436/9:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 436 9 (by decide) (by decide)
  have h8 : v (92/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 92 3 (by decide) (by decide)
  have x9 := ((((h.a).mul h.a).mul h.a).mul h.r).tiny w.c31 (by ac_rfl)
  have h9 : v 64≤1 := by simpa only [Nat.cast_ofNat] using (h.num 64 (by decide)).le
  have x10 := ((((h.a).mul h.a).mul h.b).mul h.f).tiny w.c31 (by ac_rfl)
  have h10 : v (2132/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2132 3 (by decide) (by decide)
  have h11 : v 84≤1 := by simpa only [Nat.cast_ofNat] using (h.num 84 (by decide)).le
  have x11 := ((((h.a).mul h.a).mul h.b).mul h.s).tiny w.c31 (by ac_rfl)
  have h12 : v 744≤1 := by simpa only [Nat.cast_ofNat] using (h.num 744 (by decide)).le
  have x12 := (((h.a).mul h.a).mul h.e).tiny w.c31 (by ac_rfl)
  have h13 : v 3≤1 := by simpa only [Nat.cast_ofNat] using (h.num 3 (by decide)).le
  have h14 : v 97≤1 := by simpa only [Nat.cast_ofNat] using (h.num 97 (by decide)).le
  have h15 : v 9≤1 := by simpa only [Nat.cast_ofNat] using (h.num 9 (by decide)).le
  have x13 := ((((h.a).mul h.a).mul h.f).mul h.g).tiny w.c31 (by ac_rfl)
  have h16 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have x14 := ((((h.a).mul h.a).mul h.f).mul h.r).tiny w.c31 (by ac_rfl)
  have h17 : v 6≤1 := by simpa only [Nat.cast_ofNat] using (h.num 6 (by decide)).le
  have x15 := ((((h.a).mul h.a).mul h.g).mul h.s).tiny w.c31 (by ac_rfl)
  have x16 := ((((h.a).mul h.a).mul h.r).mul h.s).tiny w.c31 (by ac_rfl)
  have x17 := ((((h.a).mul h.b).mul h.f).mul h.f).tiny w.c31 (by ac_rfl)
  have h18 : v 32≤1 := by simpa only [Nat.cast_ofNat] using (h.num 32 (by decide)).le
  unfold err7g5
  exact (((((((((((((((((((((((((((x0).right (h.label 30)).right h.d).right h0).neg).add
    (((x1).right (h.label 30)).right h1)).sub
    ((((x2).right (h.label 30)).right h.t).right h1)).sub
    ((((x3).right (h.label 30)).right h.d).right h1)).add
    ((((x4).right (h.label 30)).right h.d).right h2)).add
    (((x5).right (h.label 30)).right h3)).add
    (((x6).right (h.label 30)).right h2)).sub
    ((((x7).right h.c).right h.d).right h4)).add
    ((((((x7).right h.d).right h.d).right h.d).right h.d).right h5)).sub
    ((((x7).right h.t).right h.t).right h6)).sub
    (((((x8).right h.d).right h.d).right h.d).right h7)).sub
    ((((x8).right h.d).right h.t).right h8)).sub
    ((((x9).right h.d).right h.d).right h9)).sub
    (((((x10).right h.d).right h.d).right h.d).right h10)).sub
    ((((x10).right h.d).right h.t).right h11)).sub
    ((((x11).right h.d).right h.d).right h12)).sub
    (((x12).right h.c).right h13)).add
    (((((x12).right h.d).right h.d).right h.d).right h14)).sub
    ((((x12).right h.d).right h.t).right h15)).add
    (((x13).right h.t).right h16)).sub
    (((x14).right h.d).right h17)).add
    (((x15).right h.d).right h17)).add
    ((x16).right h17)).add
    ((((x17).right h.d).right h.d).right h18)

#print axioms small7g5At

theorem small7g5 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err7g5 x μ t c s r) := by
  simpa only [one_mul] using small7g5At h h.whole

#print axioms err7g5
#print axioms small7g5

def err7g6 (x : Upper.Raw K) (μ t _c s r : K) :=
  x.a*x.b*(μ*x.f)*(μ*x.f)*(μ^2*t)*(16/3)
    +x.a*x.b*(μ*x.f)*(μ^2*s)*(μ*x.d)*(68)
    +x.a*x.b*(μ^2*s)*(μ^2*s)*(12)
    -x.a*(μ*x.e)*(μ*x.f)*(μ*x.d)*(μ*x.d)*(14)
    -x.a*(μ*x.e)*(μ^2*s)*(μ*x.d)*(12)
    -x.a*(μ*x.f)*(μ*x.f)*(μ*x.g)*(μ*x.d)*(2/9)
    +x.a*(μ*x.f)*(μ*x.f)*(μ^2*r)
    -x.b*(μ*x.f)*(μ*x.f)*(μ*x.f)*(μ*x.d)*(20/27)
    -x.b*(μ*x.f)*(μ*x.f)*(μ^2*s)
    +(μ*x.e)*(μ*x.f)*(μ*x.f)*(μ*x.d)*(1/2)
    +(μ*x.e)*(μ*x.f)*(μ^2*s)
    +(μ*x.f)*(μ*x.f)*(μ*x.f)*(μ*x.g)*(4/81)

theorem small7g6At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*(A*B)) (err7g6 x μ t c s r) := by
  have x0 := ((((h.a).mul h.b).mul h.f).mul h.f).tiny w.c31 (by ac_rfl)
  have h0 : v (16/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 16 3 (by decide) (by decide)
  have x1 := ((((h.a).mul h.b).mul h.f).mul h.s).tiny w.c31 (by ac_rfl)
  have h1 : v 68≤1 := by simpa only [Nat.cast_ofNat] using (h.num 68 (by decide)).le
  have x2 := ((((h.a).mul h.b).mul h.s).mul h.s).tiny w.c31 (by ac_rfl)
  have h2 : v 12≤1 := by simpa only [Nat.cast_ofNat] using (h.num 12 (by decide)).le
  have x3 := (((h.a).mul h.e).mul h.f).tiny w.c31 (by ac_rfl)
  have h3 : v 14≤1 := by simpa only [Nat.cast_ofNat] using (h.num 14 (by decide)).le
  have x4 := (((h.a).mul h.e).mul h.s).tiny w.c31 (by ac_rfl)
  have x5 := ((((h.a).mul h.f).mul h.f).mul h.g).tiny w.c31 (by ac_rfl)
  have h4 : v (2/9:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2 9 (by decide) (by decide)
  have x6 := ((((h.a).mul h.f).mul h.f).mul h.r).tiny w.c31 (by ac_rfl)
  have x7 := ((((h.b).mul h.f).mul h.f).mul h.f).tiny w.c31 (by ac_rfl)
  have h5 : v (20/27:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 20 27 (by decide) (by decide)
  have x8 := ((((h.b).mul h.f).mul h.f).mul h.s).tiny w.c31 (by ac_rfl)
  have x9 := (((h.e).mul h.f).mul h.f).tiny w.c31 (by ac_rfl)
  have h6 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 2 (by decide) (by decide)
  have x10 := (((h.e).mul h.f).mul h.s).tiny w.c31 (by ac_rfl)
  have x11 := ((((h.f).mul h.f).mul h.f).mul h.g).tiny w.c31 (by ac_rfl)
  have h7 : v (4/81:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 4 81 (by decide) (by decide)
  unfold err7g6
  exact (((((((((((((x0).right h.t).right h0).add
    (((x1).right h.d).right h1)).add
    ((x2).right h2)).sub
    ((((x3).right h.d).right h.d).right h3)).sub
    (((x4).right h.d).right h2)).sub
    (((x5).right h.d).right h4)).add
    (x6)).sub
    (((x7).right h.d).right h5)).sub
    (x8)).add
    (((x9).right h.d).right h6)).add
    (x10)).add
    ((x11).right h7)

#print axioms small7g6At

theorem small7g6 (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (err7g6 x μ t c s r) := by
  simpa only [one_mul] using small7g6At h h.whole

#print axioms err7g6
#print axioms small7g6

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
def keep7 (x : Upper.Raw K) (μ t c s r : K) :=
  - 7/4*x.y 30*x.y 28*x.b*(μ^3*c)*(μ*x.d)*x.z+49/8*x.y 30*x.y 28*x.b*(μ*x.d)^4*x.z
      - 7/8*x.y 30*x.y 28*x.b*(μ^2*t)^2*x.z- 7/18*x.y 30*x.y 28*(μ*x.d)^3*(μ*x.g)*x.z
      - 7/8*x.y 30*x.y 28*(μ*x.d)^2*(μ^2*r)*x.z- 7/12*x.y 30*x.y 28*(μ*x.d)*(μ*x.g)*(μ^2*t)*x.z
      - 7/4*x.y 29*x.y 28*x.a*(μ^3*c)*(μ*x.d)+49/8*x.y 29*x.y 28*x.a*(μ*x.d)^4
      - 7/8*x.y 29*x.y 28*x.a*(μ^2*t)^2- 7/18*x.y 29*x.y 28*(μ*x.d)^3*(μ*x.f)
      - 7/8*x.y 29*x.y 28*(μ*x.d)^2*(μ^2*s)- 7/12*x.y 29*x.y 28*(μ*x.d)*(μ*x.f)*(μ^2*t)
      - 5*x.y 29*x.a^3*(μ^3*c)*(μ*x.d)+75/2*x.y 29*x.a^3*(μ*x.d)^4+10*x.y 29*x.a^3*(μ*x.d)^2*(μ^2*t)
      - 5/2*x.y 29*x.a^3*(μ^2*t)^2- 15/2*x.y 29*x.a^2*(μ*x.d)^2*(μ^2*s)
      - 5*x.y 29*x.a^2*(μ*x.d)*(μ*x.f)*(μ^2*t)- 7/12*x.y 29*x.a*(μ*x.d)^2*(μ*x.f)^2
      +1/4*x.y 29*x.a*(μ*x.f)^2*(μ^2*t)+1/4*x.y 29*x.a*(μ^2*s)^2+1/36*x.y 29*(μ*x.d)*(μ*x.f)^3
      +1/24*x.y 29*(μ*x.f)^2*(μ^2*s)+2*x.y 26*x.b*(μ^3*c)*(μ*x.d)*x.z- 7*x.y 26*x.b*(μ*x.d)^4*x.z
      +x.y 26*x.b*(μ^2*t)^2*x.z+4/9*x.y 26*(μ*x.d)^3*(μ*x.g)*x.z+x.y 26*(μ*x.d)^2*(μ^2*r)*x.z
      +2/3*x.y 26*(μ*x.d)*(μ*x.g)*(μ^2*t)*x.z+2*x.y 25*x.a*(μ^3*c)*(μ*x.d)- 7*x.y 25*x.a*(μ*x.d)^4
      +x.y 25*x.a*(μ^2*t)^2+4/9*x.y 25*(μ*x.d)^3*(μ*x.f)+x.y 25*(μ*x.d)^2*(μ^2*s)
      +2/3*x.y 25*(μ*x.d)*(μ*x.f)*(μ^2*t)

theorem filter7At [CharZero K] {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*(A*B)) (corr7 x μ t c s r-keep7 x μ t c s r) := by
  rw [show corr7 x μ t c s r-keep7 x μ t c s r=
      err7g0 x μ t c s r+err7g1 x μ t c s r+err7g2 x μ t c s r+err7g3 x μ t c s r+err7g4 x μ t c s r+err7g5 x μ t c s r+err7g6 x μ t c s r by
        unfold corr7 keep7 err7g0 err7g1 err7g2 err7g3 err7g4 err7g5 err7g6
        ring]
  exact ((((((small7g0At h w).add (small7g1At h w)).add (small7g2At h w)).add (small7g3At h w)).add (small7g4At h w)).add (small7g5At h w)).add (small7g6At h w)

#print axioms filter7At

theorem filter7 [CharZero K] (h : Radius v μ A B x t c s r) :
    Tiny v μ (A*B) (corr7 x μ t c s r-keep7 x μ t c s r) := by
  simpa only [one_mul] using filter7At h h.whole

#print axioms keep7
#print axioms filter7

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
