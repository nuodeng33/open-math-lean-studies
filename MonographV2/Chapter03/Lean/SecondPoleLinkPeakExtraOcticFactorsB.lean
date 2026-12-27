import SecondPoleLinkPeakExtraOcticNarrow
import SecondPoleLinkPeakExtraOcticMix

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ U V A B : Γ} {x y p q r s : K} {m n : ℕ}


theorem Mark.coefficient {z α : K}
    (h : Mark v μ δ U V n x p r) (k : δ*width U V n≤v α) (na : α≠0)
    (tiny : Tiny v μ (v α) (r-s))
    (e : z=3*((p+μ*s)/α)) (t : v 3=1) :
    v (μ^(layer n)*(3*x)/α-z)<1 := by
  have a := v.map_add_lt (h.line.rest.trans_le k) tiny.lt
  rw [show μ^(layer n)*x-p-μ*r+μ*(r-s)=μ^(layer n)*x-(p+μ*s) by ring] at a
  have b := pos_of_ne_zero ((_root_.map_ne_zero v).mpr na)
  rw [e,show μ^(layer n)*(3*x)/α-3*((p+μ*s)/α)=3*((μ^(layer n)*x-(p+μ*s))/α) by ring,
    map_mul,t,one_mul,map_div₀,div_lt_one₀ b]
  exact a

theorem pair_left (b : 0<B) (l : B≤V) (k : δ*U*V≤A*B) : δ*U≤A :=
  (mul_le_mul_iff_left₀ b).mp ((mul_le_mul_of_nonneg_left l zero_le).trans k)

theorem pair_right (a : 0<A) (l : A≤U) (k : δ*U*V≤A*B) : δ*V≤B := by
  apply (mul_le_mul_iff_right₀ a).mp
  rw [mul_left_comm,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l zero_le) zero_le).trans k

#print axioms Mark.coefficient
#print axioms pair_left
#print axioms pair_right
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

def valueA0 {R : Type} [CommRing R] (w : Point R) :=
  6*w.d^2*w.f- 3*w.L*w.d^2- 120*w.a*w.d^3

theorem mapA0 {R S : Type} [CommRing R] [CommRing S] (u : R→+*S) (w : Point R) :
    u (valueA0 w)=valueA0 (Point.map u w) := by
  simp only [valueA0,Point.map,map_sub,map_mul,map_pow,map_ofNat]

#print axioms valueA0
#print axioms mapA0
def mainA0 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  - 40*x.a*(μ*x.d)^3+2*(μ*x.d)^2*(μ*x.f)
#print axioms mainA0
def corrA0 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  - 35/128*x.y 30^3*(μ*x.d)^2*x.z^3- 225/16*x.y 30^2*x.a*(μ*x.d)^2*x.z^2
      +21/32*x.y 30^2*(μ*x.d)*(μ*x.f)*x.z^2+7/8*x.y 30*x.y 28*(μ*x.d)^2*x.z
      +75/2*x.y 30*x.a^2*(μ*x.d)^2*x.z- 1/2*x.y 30*x.a*(μ*x.d)*(μ*x.f)*x.z- 1/8*x.y 30*(μ*x.f)^2*x.z
      +45*x.y 28*x.a*(μ*x.d)^2- 2*x.y 28*(μ*x.d)*(μ*x.f)- x.y 26*(μ*x.d)^2*x.z+100*x.a^3*(μ*x.d)^2
      - 6*x.a^2*(μ*x.d)*(μ*x.f)- 1/3*x.a*(μ*x.f)^2
#print axioms corrA0
def errA0g0 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  -(x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*(35/128))
    -x.a*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*x.z*x.z*(225/16)
    +x.a*x.y 28*(μ*x.d)*(μ*x.d)*(45)
    +(μ*x.f)*x.y 30*x.y 30*(μ*x.d)*x.z*x.z*(21/32)
    -(μ*x.f)*x.y 28*(μ*x.d)*(2)
    +x.a*x.a*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(75/2)
    -x.a*(μ*x.f)*x.z*x.y 30*(μ*x.d)*(1/2)
    -(μ*x.f)*(μ*x.f)*x.z*x.y 30*(1/8)
    +x.a*x.a*x.a*(μ*x.d)*(μ*x.d)*(100)
    -x.a*x.a*(μ*x.f)*(μ*x.d)*(6)
    -x.a*(μ*x.f)*(μ*x.f)*(1/3)

theorem smallA0g0At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*A) (errA0g0 x μ t c s r) := by
  have x0 := ((((Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.a03 (by ac_rfl)
  have h0 : v (35/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 128 (by decide) (by decide)
  have x1 := (h.a).tiny w.a1 (by ac_rfl)
  have h1 : v (225/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 225 16 (by decide) (by decide)
  have h2 : v 45≤1 := by simpa only [Nat.cast_ofNat] using (h.num 45 (by decide)).le
  have x2 := (h.f).tiny w.a1 (by ac_rfl)
  have h3 : v (21/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  have h4 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have x3 := (((h.a).mul h.a).mul (Radius.z v x)).tiny w.a21 (by ac_rfl)
  have h5 : v (75/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 75 2 (by decide) (by decide)
  have x4 := (((h.a).mul h.f).mul (Radius.z v x)).tiny w.a21 (by ac_rfl)
  have h6 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 2 (by decide) (by decide)
  have x5 := (((h.f).mul h.f).mul (Radius.z v x)).tiny w.a21 (by ac_rfl)
  have h7 : v (1/8:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 8 (by decide) (by decide)
  have x6 := (((h.a).mul h.a).mul h.a).tiny w.a3 (by ac_rfl)
  have h8 : v 100≤1 := by simpa only [Nat.cast_ofNat] using (h.num 100 (by decide)).le
  have x7 := (((h.a).mul h.a).mul h.f).tiny w.a3 (by ac_rfl)
  have h9 : v 6≤1 := by simpa only [Nat.cast_ofNat] using (h.num 6 (by decide)).le
  have x8 := (((h.a).mul h.f).mul h.f).tiny w.a3 (by ac_rfl)
  have h10 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 3 (by decide) (by decide)
  unfold errA0g0
  exact (((((((((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).shrink w.d w.pos).right h.d).right h0).neg).sub
    ((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h1)).add
    (((((x1).right (h.label 28)).right h.d).right h.d).right h2)).add
    (((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.cond.label.le).right h.cond.label.le).right h3)).sub
    ((((x2).right (h.label 28)).right h.d).right h4)).add
    (((((x3).right (h.label 30)).right h.d).right h.d).right h5)).sub
    ((((x4).right (h.label 30)).right h.d).right h6)).sub
    (((x5).right (h.label 30)).right h7)).add
    ((((x6).right h.d).right h.d).right h8)).sub
    (((x7).right h.d).right h9)).sub
    ((x8).right h10)

#print axioms smallA0g0At

theorem smallA0g0 (h : Radius v μ A B x t c s r) :
    Tiny v μ A (errA0g0 x μ t c s r) := by
  simpa only [one_mul] using smallA0g0At h h.whole

#print axioms errA0g0
#print axioms smallA0g0
def keepA0 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  7/8*x.y 30*x.y 28*(μ*x.d)^2*x.z- x.y 26*(μ*x.d)^2*x.z

theorem filterA0At [CharZero K] {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*A) (corrA0 x μ t c s r-keepA0 x μ t c s r) := by
  rw [show corrA0 x μ t c s r-keepA0 x μ t c s r=
      errA0g0 x μ t c s r by
        unfold corrA0 keepA0 errA0g0
        ring]
  exact smallA0g0At h w

#print axioms filterA0At

theorem filterA0 [CharZero K] (h : Radius v μ A B x t c s r) :
    Tiny v μ A (corrA0 x μ t c s r-keepA0 x μ t c s r) := by
  simpa only [one_mul] using filterA0At h h.whole

#print axioms keepA0
#print axioms filterA0

theorem clearA0 [CharZero K] (x : Upper.Raw K) (μ t c s r A B : K) (ha : A≠0) (_hb : B≠0) :
    valueA0 (sample x μ t c s r A B)=3*((mainA0 x μ t c s r+μ*keepA0 x μ t c s r)/A) := by
  simp only [valueA0,sample,mainA0,keepA0]
  field_simp
  ring

theorem estimateA0 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (h : Data v μ δ I J x Y T V W P L)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (bj : v B≤J) :
    v (μ^3*(3*(Upper.c0 V P))/A-valueA0 (sample x μ t c s r A B))<1 := by
  have p : Mark v μ δ I J 14 (Upper.c0 V P) (mainA0 x μ t c s r) (corrA0 x μ t c s r) := h.c0
  exact p.coefficient (pair_left k.cond.b bj ab) ha (filterA0 k) (clearA0 x μ t c s r A B ha hb) h.three

#print axioms clearA0
#print axioms estimateA0

def valueA1 {R : Type} [CommRing R] (w : Point R) :=
  15*w.d*w.f- 3*w.L*w.d- 180*w.a*w.d^2

theorem mapA1 {R S : Type} [CommRing R] [CommRing S] (u : R→+*S) (w : Point R) :
    u (valueA1 w)=valueA1 (Point.map u w) := by
  simp only [valueA1,Point.map,map_sub,map_mul,map_pow,map_ofNat]

#print axioms valueA1
#print axioms mapA1
def mainA1 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  - 60*x.a*(μ*x.d)^2+5*(μ*x.d)*(μ*x.f)
#print axioms mainA1
def corrA1 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  - 35/128*x.y 30^3*(μ*x.d)*x.z^3- 225/16*x.y 30^2*x.a*(μ*x.d)*x.z^2+41/64*x.y 30^2*(μ*x.f)*x.z^2
      +7/8*x.y 30*x.y 28*(μ*x.d)*x.z+75/2*x.y 30*x.a^2*(μ*x.d)*x.z- 5/4*x.y 30*x.a*(μ*x.f)*x.z
      +45*x.y 28*x.a*(μ*x.d)- 2*x.y 28*(μ*x.f)- x.y 26*(μ*x.d)*x.z+100*x.a^3*(μ*x.d)- 15*x.a^2*(μ*x.f)
#print axioms corrA1
def errA1g0 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  -(x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(μ*x.d)*(35/128))
    -x.a*x.y 30*x.y 30*(μ*x.d)*x.z*x.z*(225/16)
    +x.a*x.y 28*(μ*x.d)*(45)
    +(μ*x.f)*x.y 30*x.y 30*x.z*x.z*(41/64)
    -(μ*x.f)*x.y 28*(2)
    +x.a*x.a*x.z*x.y 30*(μ*x.d)*(75/2)
    -x.a*(μ*x.f)*x.z*x.y 30*(5/4)
    +x.a*x.a*x.a*(μ*x.d)*(100)
    -x.a*x.a*(μ*x.f)*(15)

theorem smallA1g0At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*A) (errA1g0 x μ t c s r) := by
  have x0 := ((((Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.a03 (by ac_rfl)
  have h0 : v (35/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 128 (by decide) (by decide)
  have x1 := (h.a).tiny w.a1 (by ac_rfl)
  have h1 : v (225/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 225 16 (by decide) (by decide)
  have h2 : v 45≤1 := by simpa only [Nat.cast_ofNat] using (h.num 45 (by decide)).le
  have x2 := (h.f).tiny w.a1 (by ac_rfl)
  have h3 : v (41/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 41 64 (by decide) (by decide)
  have h4 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have x3 := (((h.a).mul h.a).mul (Radius.z v x)).tiny w.a21 (by ac_rfl)
  have h5 : v (75/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 75 2 (by decide) (by decide)
  have x4 := (((h.a).mul h.f).mul (Radius.z v x)).tiny w.a21 (by ac_rfl)
  have h6 : v (5/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have x5 := (((h.a).mul h.a).mul h.a).tiny w.a3 (by ac_rfl)
  have h7 : v 100≤1 := by simpa only [Nat.cast_ofNat] using (h.num 100 (by decide)).le
  have x6 := (((h.a).mul h.a).mul h.f).tiny w.a3 (by ac_rfl)
  have h8 : v 15≤1 := by simpa only [Nat.cast_ofNat] using (h.num 15 (by decide)).le
  unfold errA1g0
  exact ((((((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).shrink w.d w.pos).right h0).neg).sub
    (((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.cond.label.le).right h.cond.label.le).right h1)).add
    ((((x1).right (h.label 28)).right h.d).right h2)).add
    ((((((x2).right (h.label 30)).right (h.label 30)).right h.cond.label.le).right h.cond.label.le).right h3)).sub
    (((x2).right (h.label 28)).right h4)).add
    ((((x3).right (h.label 30)).right h.d).right h5)).sub
    (((x4).right (h.label 30)).right h6)).add
    (((x5).right h.d).right h7)).sub
    ((x6).right h8)

#print axioms smallA1g0At

theorem smallA1g0 (h : Radius v μ A B x t c s r) :
    Tiny v μ A (errA1g0 x μ t c s r) := by
  simpa only [one_mul] using smallA1g0At h h.whole

#print axioms errA1g0
#print axioms smallA1g0
def keepA1 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  7/8*x.y 30*x.y 28*(μ*x.d)*x.z- x.y 26*(μ*x.d)*x.z

theorem filterA1At [CharZero K] {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*A) (corrA1 x μ t c s r-keepA1 x μ t c s r) := by
  rw [show corrA1 x μ t c s r-keepA1 x μ t c s r=
      errA1g0 x μ t c s r by
        unfold corrA1 keepA1 errA1g0
        ring]
  exact smallA1g0At h w

#print axioms filterA1At

theorem filterA1 [CharZero K] (h : Radius v μ A B x t c s r) :
    Tiny v μ A (corrA1 x μ t c s r-keepA1 x μ t c s r) := by
  simpa only [one_mul] using filterA1At h h.whole

#print axioms keepA1
#print axioms filterA1

theorem clearA1 [CharZero K] (x : Upper.Raw K) (μ t c s r A B : K) (ha : A≠0) (_hb : B≠0) :
    valueA1 (sample x μ t c s r A B)=3*((mainA1 x μ t c s r+μ*keepA1 x μ t c s r)/A) := by
  simp only [valueA1,sample,mainA1,keepA1]
  field_simp
  ring

theorem estimateA1 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (h : Data v μ δ I J x Y T V W P L)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (bj : v B≤J) :
    v (μ^2*(3*(Upper.c1 V W L))/A-valueA1 (sample x μ t c s r A B))<1 := by
  have p : Mark v μ δ I J 10 (Upper.c1 V W L) (mainA1 x μ t c s r) (corrA1 x μ t c s r) := h.c1
  exact p.coefficient (pair_left k.cond.b bj ab) ha (filterA1 k) (clearA1 x μ t c s r A B ha hb) h.three

#print axioms clearA1
#print axioms estimateA1

def valueA2 {R : Type} [CommRing R] (w : Point R) :=
  5*w.f- w.L- 120*w.a*w.d

theorem mapA2 {R S : Type} [CommRing R] [CommRing S] (u : R→+*S) (w : Point R) :
    u (valueA2 w)=valueA2 (Point.map u w) := by
  simp only [valueA2,Point.map,map_sub,map_mul,map_ofNat]

#print axioms valueA2
#print axioms mapA2
def mainA2 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  - 40*x.a*(μ*x.d)+5/3*(μ*x.f)
#print axioms mainA2
def corrA2 (x : Upper.Raw K) (_μ _t _c _s _r : K) :=
  - 35/384*x.y 30^3*x.z^3- 75/16*x.y 30^2*x.a*x.z^2+7/24*x.y 30*x.y 28*x.z+25/2*x.y 30*x.a^2*x.z
      +15*x.y 28*x.a- 1/3*x.y 26*x.z+100/3*x.a^3
#print axioms corrA2
def errA2g0 (x : Upper.Raw K) (_μ _t _c _s _r : K) :=
  -(x.z*x.z*x.z*x.y 30*x.y 30*x.y 30*(35/384))
    -x.a*x.y 30*x.y 30*x.z*x.z*(75/16)
    +x.a*x.y 28*(15)
    +x.a*x.a*x.z*x.y 30*(25/2)
    +x.a*x.a*x.a*(100/3)

theorem smallA2g0 (h : Radius v μ A B x t c s r) :
    Tiny v μ A (errA2g0 x μ t c s r) := by
  have x0 := ((((Radius.z v x)).mul (Radius.z v x)).mul (Radius.z v x)).tiny h.cond.a03 (by ac_rfl)
  have h0 : v (35/384:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 35 384 (by decide) (by decide)
  have x1 := (h.a).tiny h.cond.a1 (by ac_rfl)
  have h1 : v (75/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 75 16 (by decide) (by decide)
  have h2 : v 15≤1 := by simpa only [Nat.cast_ofNat] using (h.num 15 (by decide)).le
  have x2 := (((h.a).mul h.a).mul (Radius.z v x)).tiny h.cond.a21 (by ac_rfl)
  have h3 : v (25/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 25 2 (by decide) (by decide)
  have x3 := (((h.a).mul h.a).mul h.a).tiny h.cond.a3 (by ac_rfl)
  have h4 : v (100/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 100 3 (by decide) (by decide)
  unfold errA2g0
  exact (((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 30)).right h0).neg).sub
    ((((((x1).right (h.label 30)).right (h.label 30)).right h.cond.label.le).right h.cond.label.le).right h1)).add
    (((x1).right (h.label 28)).right h2)).add
    (((x2).right (h.label 30)).right h3)).add
    ((x3).right h4)

#print axioms errA2g0
#print axioms smallA2g0
def keepA2 (x : Upper.Raw K) (_μ _t _c _s _r : K) :=
  7/24*x.y 30*x.y 28*x.z- 1/3*x.y 26*x.z

theorem filterA2 [CharZero K] (h : Radius v μ A B x t c s r) :
    Tiny v μ A (corrA2 x μ t c s r-keepA2 x μ t c s r) := by
  rw [show corrA2 x μ t c s r-keepA2 x μ t c s r=
      errA2g0 x μ t c s r by
        unfold corrA2 keepA2 errA2g0
        ring]
  exact smallA2g0 h

#print axioms keepA2
#print axioms filterA2

theorem clearA2 [CharZero K] (x : Upper.Raw K) (μ t c s r A B : K) (ha : A≠0) (_hb : B≠0) :
    valueA2 (sample x μ t c s r A B)=3*((mainA2 x μ t c s r+μ*keepA2 x μ t c s r)/A) := by
  simp only [valueA2,sample,mainA2,keepA2]
  field_simp
  ring

theorem estimateA2 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (h : Data v μ δ I J x Y T V W P L)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (bj : v B≤J) :
    v (μ^1*(3*(Upper.c2 V W L))/A-valueA2 (sample x μ t c s r A B))<1 := by
  have p : Mark v μ δ I J 6 (Upper.c2 V W L) (mainA2 x μ t c s r) (corrA2 x μ t c s r) := h.c2
  exact p.coefficient (pair_left k.cond.b bj ab) ha (filterA2 k) (clearA2 x μ t c s r A B ha hb) h.three

#print axioms clearA2
#print axioms estimateA2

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

def valueB0 {R : Type} [CommRing R] (w : Point R) :=
  w.P*w.f^2+6*w.d^2*w.g- 180*w.P*w.a^2*w.d^2- 3*w.Q*w.d^2- 120*w.b*w.d^3

theorem mapB0 {R S : Type} [CommRing R] [CommRing S] (u : R→+*S) (w : Point R) :
    u (valueB0 w)=valueB0 (Point.map u w) := by
  simp only [valueB0,Point.map,map_add,map_sub,map_mul,map_pow,map_ofNat]

#print axioms valueB0
#print axioms mapB0
def mainB0 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  - 40*x.b*(μ*x.d)^3+2*(μ*x.d)^2*(μ*x.g)
#print axioms mainB0
def corrB0 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  - 77/128*x.y 30^2*x.y 29*(μ*x.d)^2*x.z^2- 225/16*x.y 30^2*x.b*(μ*x.d)^2*x.z^2
      +21/32*x.y 30^2*(μ*x.d)*(μ*x.g)*x.z^2- 49/8*x.y 30*x.y 29*x.a*(μ*x.d)^2*x.z
      +7/12*x.y 30*x.y 29*(μ*x.d)*(μ*x.f)*x.z+5/8*x.y 30*x.y 27*(μ*x.d)^2*x.z^2
      +15*x.y 30*x.a*x.b*(μ*x.d)^2*x.z- 1/2*x.y 30*x.a*(μ*x.d)*(μ*x.g)*x.z+7/8*x.y 29*x.y 28*(μ*x.d)^2
      +15/2*x.y 29*x.a^2*(μ*x.d)^2- 1/24*x.y 29*(μ*x.f)^2+45*x.y 28*x.b*(μ*x.d)^2
      - 2*x.y 28*(μ*x.d)*(μ*x.g)+7*x.y 27*x.a*(μ*x.d)^2*x.z- 2/3*x.y 27*(μ*x.d)*(μ*x.f)*x.z
      - x.y 25*(μ*x.d)^2+780*x.a^2*x.b*(μ*x.d)^2- 6*x.a^2*(μ*x.d)*(μ*x.g)- 80*x.a*x.b*(μ*x.d)*(μ*x.f)
      +5/3*x.b*(μ*x.f)^2
#print axioms corrB0
def errB0g0 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  -(x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(77/128))
    +x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(μ*x.d)*(5/8)
    -x.b*x.y 30*x.y 30*(μ*x.d)*(μ*x.d)*x.z*x.z*(225/16)
    +x.b*x.y 28*(μ*x.d)*(μ*x.d)*(45)
    +(μ*x.g)*x.y 30*x.y 30*(μ*x.d)*x.z*x.z*(21/32)
    -(μ*x.g)*x.y 28*(μ*x.d)*(2)
    -x.a*x.z*x.y 30*x.y 29*(μ*x.d)*(μ*x.d)*(49/8)
    +x.a*x.z*x.y 27*(μ*x.d)*(μ*x.d)*(7)
    +(μ*x.f)*x.z*x.y 30*x.y 29*(μ*x.d)*(7/12)
    -(μ*x.f)*x.z*x.y 27*(μ*x.d)*(2/3)
    +x.a*x.b*x.z*x.y 30*(μ*x.d)*(μ*x.d)*(15)
    -x.a*(μ*x.g)*x.z*x.y 30*(μ*x.d)*(1/2)
    +x.a*x.a*x.b*(μ*x.d)*(μ*x.d)*(780)
    -x.a*x.a*(μ*x.g)*(μ*x.d)*(6)
    -x.a*x.b*(μ*x.f)*(μ*x.d)*(80)
    +x.b*(μ*x.f)*(μ*x.f)*(5/3)

theorem smallB0g0At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*B) (errB0g0 x μ t c s r) := by
  have x0 := (((Radius.z v x)).mul (Radius.z v x)).tiny w.b02 (by ac_rfl)
  have h0 : v (77/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 77 128 (by decide) (by decide)
  have h1 : v (5/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have x1 := (h.b).tiny w.b1 (by ac_rfl)
  have h2 : v (225/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 225 16 (by decide) (by decide)
  have h3 : v 45≤1 := by simpa only [Nat.cast_ofNat] using (h.num 45 (by decide)).le
  have x2 := (h.g).tiny w.b1 (by ac_rfl)
  have h4 : v (21/32:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 21 32 (by decide) (by decide)
  have h5 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have x3 := ((h.a).mul (Radius.z v x)).tiny w.b11 (by ac_rfl)
  have h6 : v (49/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 49 8 (by decide) (by decide)
  have h7 : v 7≤1 := by simpa only [Nat.cast_ofNat] using (h.num 7 (by decide)).le
  have x4 := ((h.f).mul (Radius.z v x)).tiny w.b11 (by ac_rfl)
  have h8 : v (7/12:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 12 (by decide) (by decide)
  have h9 : v (2/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 2 3 (by decide) (by decide)
  have x5 := (((h.a).mul h.b).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h10 : v 15≤1 := by simpa only [Nat.cast_ofNat] using (h.num 15 (by decide)).le
  have x6 := (((h.a).mul h.g).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h11 : v (1/2:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 2 (by decide) (by decide)
  have x7 := (((h.a).mul h.a).mul h.b).tiny w.b21 (by ac_rfl)
  have h12 : v 780≤1 := by simpa only [Nat.cast_ofNat] using (h.num 780 (by decide)).le
  have x8 := (((h.a).mul h.a).mul h.g).tiny w.b21 (by ac_rfl)
  have h13 : v 6≤1 := by simpa only [Nat.cast_ofNat] using (h.num 6 (by decide)).le
  have x9 := (((h.a).mul h.b).mul h.f).tiny w.b21 (by ac_rfl)
  have h14 : v 80≤1 := by simpa only [Nat.cast_ofNat] using (h.num 80 (by decide)).le
  have x10 := (((h.b).mul h.f).mul h.f).tiny w.b21 (by ac_rfl)
  have h15 : v (5/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 3 (by decide) (by decide)
  unfold errB0g0
  exact ((((((((((((((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h0).neg).add
    ((((((x0).right (h.label 30)).right (h.label 27)).right h.d).right h.d).right h1)).sub
    ((((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.d).right h.cond.label.le).right h.cond.label.le).right h2)).add
    (((((x1).right (h.label 28)).right h.d).right h.d).right h3)).add
    (((((((x2).right (h.label 30)).right (h.label 30)).right h.d).right h.cond.label.le).right h.cond.label.le).right h4)).sub
    ((((x2).right (h.label 28)).right h.d).right h5)).sub
    ((((((x3).right (h.label 30)).right (h.label 29)).right h.d).right h.d).right h6)).add
    (((((x3).right (h.label 27)).right h.d).right h.d).right h7)).add
    (((((x4).right (h.label 30)).right (h.label 29)).right h.d).right h8)).sub
    ((((x4).right (h.label 27)).right h.d).right h9)).add
    (((((x5).right (h.label 30)).right h.d).right h.d).right h10)).sub
    ((((x6).right (h.label 30)).right h.d).right h11)).add
    ((((x7).right h.d).right h.d).right h12)).sub
    (((x8).right h.d).right h13)).sub
    (((x9).right h.d).right h14)).add
    ((x10).right h15)

#print axioms smallB0g0At

theorem smallB0g0 (h : Radius v μ A B x t c s r) :
    Tiny v μ B (errB0g0 x μ t c s r) := by
  simpa only [one_mul] using smallB0g0At h h.whole

#print axioms errB0g0
#print axioms smallB0g0
def keepB0 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  7/8*x.y 29*x.y 28*(μ*x.d)^2+15/2*x.y 29*x.a^2*(μ*x.d)^2- 1/24*x.y 29*(μ*x.f)^2- x.y 25*(μ*x.d)^2

theorem filterB0At [CharZero K] {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*B) (corrB0 x μ t c s r-keepB0 x μ t c s r) := by
  rw [show corrB0 x μ t c s r-keepB0 x μ t c s r=
      errB0g0 x μ t c s r by
        unfold corrB0 keepB0 errB0g0
        ring]
  exact smallB0g0At h w

#print axioms filterB0At

theorem filterB0 [CharZero K] (h : Radius v μ A B x t c s r) :
    Tiny v μ B (corrB0 x μ t c s r-keepB0 x μ t c s r) := by
  simpa only [one_mul] using filterB0At h h.whole

#print axioms keepB0
#print axioms filterB0

theorem clearB0 [CharZero K] (x : Upper.Raw K) (μ t c s r A B : K) (ha : A≠0) (hb : B≠0) :
    valueB0 (sample x μ t c s r A B)=3*((mainB0 x μ t c s r+μ*keepB0 x μ t c s r)/B) := by
  simp only [valueB0,sample,mainB0,keepB0]
  field_simp
  ring

theorem estimateB0 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (h : Data v μ δ I J x Y T V W P L)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (ai : v A≤I) :
    v (μ^3*(3*(Upper.d0 V P))/B-valueB0 (sample x μ t c s r A B))<1 := by
  have p : Mark v μ δ I J 15 (Upper.d0 V P) (mainB0 x μ t c s r) (corrB0 x μ t c s r) := h.d0
  exact p.coefficient (pair_right k.cond.a ai ab) hb (filterB0 k) (clearB0 x μ t c s r A B ha hb) h.three

#print axioms clearB0
#print axioms estimateB0

def valueB1 {R : Type} [CommRing R] (w : Point R) :=
  15*w.d*w.g- 180*w.P*w.a^2*w.d- 3*w.Q*w.d- 180*w.b*w.d^2

theorem mapB1 {R S : Type} [CommRing R] [CommRing S] (u : R→+*S) (w : Point R) :
    u (valueB1 w)=valueB1 (Point.map u w) := by
  simp only [valueB1,Point.map,map_sub,map_mul,map_pow,map_ofNat]

#print axioms valueB1
#print axioms mapB1
def mainB1 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  - 60*x.b*(μ*x.d)^2+5*(μ*x.d)*(μ*x.g)
#print axioms mainB1
def corrB1 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  - 77/128*x.y 30^2*x.y 29*(μ*x.d)*x.z^2- 225/16*x.y 30^2*x.b*(μ*x.d)*x.z^2+41/64*x.y 30^2*(μ*x.g)*x.z^2
      - 49/8*x.y 30*x.y 29*x.a*(μ*x.d)*x.z+7/24*x.y 30*x.y 29*(μ*x.f)*x.z
      +5/8*x.y 30*x.y 27*(μ*x.d)*x.z^2+15*x.y 30*x.a*x.b*(μ*x.d)*x.z- 5/4*x.y 30*x.a*(μ*x.g)*x.z
      +1/16*x.y 30*(μ*x.e)*x.z+7/8*x.y 29*x.y 28*(μ*x.d)+15/2*x.y 29*x.a^2*(μ*x.d)
      +45*x.y 28*x.b*(μ*x.d)- 2*x.y 28*(μ*x.g)+7*x.y 27*x.a*(μ*x.d)*x.z- 1/3*x.y 27*(μ*x.f)*x.z
      - x.y 25*(μ*x.d)+780*x.a^2*x.b*(μ*x.d)- 15*x.a^2*(μ*x.g)- 40*x.a*x.b*(μ*x.f)- 5/2*x.a*(μ*x.e)
#print axioms corrB1
def errB1g0 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  -(x.z*x.z*x.y 30*x.y 30*x.y 29*(μ*x.d)*(77/128))
    +x.z*x.z*x.y 30*x.y 27*(μ*x.d)*(5/8)
    -x.b*x.y 30*x.y 30*(μ*x.d)*x.z*x.z*(225/16)
    +x.b*x.y 28*(μ*x.d)*(45)
    +(μ*x.g)*x.y 30*x.y 30*x.z*x.z*(41/64)
    -(μ*x.g)*x.y 28*(2)
    -x.a*x.z*x.y 30*x.y 29*(μ*x.d)*(49/8)
    +x.a*x.z*x.y 27*(μ*x.d)*(7)
    +(μ*x.f)*x.z*x.y 30*x.y 29*(7/24)
    -(μ*x.f)*x.z*x.y 27*(1/3)
    +x.a*x.b*x.z*x.y 30*(μ*x.d)*(15)
    -x.a*(μ*x.g)*x.z*x.y 30*(5/4)
    +(μ*x.e)*x.z*x.y 30*(1/16)
    +x.a*x.a*x.b*(μ*x.d)*(780)
    -x.a*x.a*(μ*x.g)*(15)
    -x.a*x.b*(μ*x.f)*(40)
    -x.a*(μ*x.e)*(5/2)

theorem smallB1g0At {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*B) (errB1g0 x μ t c s r) := by
  have x0 := (((Radius.z v x)).mul (Radius.z v x)).tiny w.b02 (by ac_rfl)
  have h0 : v (77/128:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 77 128 (by decide) (by decide)
  have h1 : v (5/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 8 (by decide) (by decide)
  have x1 := (h.b).tiny w.b1 (by ac_rfl)
  have h2 : v (225/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 225 16 (by decide) (by decide)
  have h3 : v 45≤1 := by simpa only [Nat.cast_ofNat] using (h.num 45 (by decide)).le
  have x2 := (h.g).tiny w.b1 (by ac_rfl)
  have h4 : v (41/64:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 41 64 (by decide) (by decide)
  have h5 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (h.num 2 (by decide)).le
  have x3 := ((h.a).mul (Radius.z v x)).tiny w.b11 (by ac_rfl)
  have h6 : v (49/8:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 49 8 (by decide) (by decide)
  have h7 : v 7≤1 := by simpa only [Nat.cast_ofNat] using (h.num 7 (by decide)).le
  have x4 := ((h.f).mul (Radius.z v x)).tiny w.b11 (by ac_rfl)
  have h8 : v (7/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 24 (by decide) (by decide)
  have h9 : v (1/3:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 3 (by decide) (by decide)
  have x5 := (((h.a).mul h.b).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h10 : v 15≤1 := by simpa only [Nat.cast_ofNat] using (h.num 15 (by decide)).le
  have x6 := (((h.a).mul h.g).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h11 : v (5/4:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 4 (by decide) (by decide)
  have x7 := ((h.e).mul (Radius.z v x)).tiny w.b111 (by ac_rfl)
  have h12 : v (1/16:K)≤1 := by simpa only [Nat.cast_one,Nat.cast_ofNat] using h.rational 1 16 (by decide) (by decide)
  have x8 := (((h.a).mul h.a).mul h.b).tiny w.b21 (by ac_rfl)
  have h13 : v 780≤1 := by simpa only [Nat.cast_ofNat] using (h.num 780 (by decide)).le
  have x9 := (((h.a).mul h.a).mul h.g).tiny w.b21 (by ac_rfl)
  have x10 := (((h.a).mul h.b).mul h.f).tiny w.b21 (by ac_rfl)
  have h14 : v 40≤1 := by simpa only [Nat.cast_ofNat] using (h.num 40 (by decide)).le
  have x11 := ((h.a).mul h.e).tiny w.b21 (by ac_rfl)
  have h15 : v (5/2:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 2 (by decide) (by decide)
  unfold errB1g0
  exact ((((((((((((((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h.d).right h0).neg).add
    (((((x0).right (h.label 30)).right (h.label 27)).right h.d).right h1)).sub
    (((((((x1).right (h.label 30)).right (h.label 30)).right h.d).right h.cond.label.le).right h.cond.label.le).right h2)).add
    ((((x1).right (h.label 28)).right h.d).right h3)).add
    ((((((x2).right (h.label 30)).right (h.label 30)).right h.cond.label.le).right h.cond.label.le).right h4)).sub
    (((x2).right (h.label 28)).right h5)).sub
    (((((x3).right (h.label 30)).right (h.label 29)).right h.d).right h6)).add
    ((((x3).right (h.label 27)).right h.d).right h7)).add
    ((((x4).right (h.label 30)).right (h.label 29)).right h8)).sub
    (((x4).right (h.label 27)).right h9)).add
    ((((x5).right (h.label 30)).right h.d).right h10)).sub
    (((x6).right (h.label 30)).right h11)).add
    (((x7).right (h.label 30)).right h12)).add
    (((x8).right h.d).right h13)).sub
    ((x9).right h10)).sub
    ((x10).right h14)).sub
    ((x11).right h15)

#print axioms smallB1g0At

theorem smallB1g0 (h : Radius v μ A B x t c s r) :
    Tiny v μ B (errB1g0 x μ t c s r) := by
  simpa only [one_mul] using smallB1g0At h h.whole

#print axioms errB1g0
#print axioms smallB1g0
def keepB1 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  7/8*x.y 29*x.y 28*(μ*x.d)+15/2*x.y 29*x.a^2*(μ*x.d)- x.y 25*(μ*x.d)

theorem filterB1At [CharZero K] {Δ : Γ} (h : Radius v μ A B x t c s r) (w : Narrow v μ A B x Δ) :
    Tiny v μ (Δ*B) (corrB1 x μ t c s r-keepB1 x μ t c s r) := by
  rw [show corrB1 x μ t c s r-keepB1 x μ t c s r=
      errB1g0 x μ t c s r by
        unfold corrB1 keepB1 errB1g0
        ring]
  exact smallB1g0At h w

#print axioms filterB1At

theorem filterB1 [CharZero K] (h : Radius v μ A B x t c s r) :
    Tiny v μ B (corrB1 x μ t c s r-keepB1 x μ t c s r) := by
  simpa only [one_mul] using filterB1At h h.whole

#print axioms keepB1
#print axioms filterB1

theorem clearB1 [CharZero K] (x : Upper.Raw K) (μ t c s r A B : K) (ha : A≠0) (hb : B≠0) :
    valueB1 (sample x μ t c s r A B)=3*((mainB1 x μ t c s r+μ*keepB1 x μ t c s r)/B) := by
  simp only [valueB1,sample,mainB1,keepB1]
  field_simp
  ring

theorem estimateB1 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (h : Data v μ δ I J x Y T V W P L)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (ai : v A≤I) :
    v (μ^2*(3*(Upper.d1 V W P L))/B-valueB1 (sample x μ t c s r A B))<1 := by
  have p : Mark v μ δ I J 11 (Upper.d1 V W P L) (mainB1 x μ t c s r) (corrB1 x μ t c s r) := h.d1
  exact p.coefficient (pair_right k.cond.a ai ab) hb (filterB1 k) (clearB1 x μ t c s r A B ha hb) h.three

#print axioms clearB1
#print axioms estimateB1

def valueB2 {R : Type} [CommRing R] (w : Point R) :=
  5*w.g- 60*w.P*w.a^2- w.Q- 120*w.b*w.d

theorem mapB2 {R S : Type} [CommRing R] [CommRing S] (u : R→+*S) (w : Point R) :
    u (valueB2 w)=valueB2 (Point.map u w) := by
  simp only [valueB2,Point.map,map_sub,map_mul,map_pow,map_ofNat]

#print axioms valueB2
#print axioms mapB2
def mainB2 (x : Upper.Raw K) (μ _t _c _s _r : K) :=
  - 40*x.b*(μ*x.d)+5/3*(μ*x.g)
#print axioms mainB2
def corrB2 (x : Upper.Raw K) (_μ _t _c _s _r : K) :=
  - 77/384*x.y 30^2*x.y 29*x.z^2- 75/16*x.y 30^2*x.b*x.z^2- 49/24*x.y 30*x.y 29*x.a*x.z
      +5/24*x.y 30*x.y 27*x.z^2+5*x.y 30*x.a*x.b*x.z+7/24*x.y 29*x.y 28+5/2*x.y 29*x.a^2+15*x.y 28*x.b
      +7/3*x.y 27*x.a*x.z- 1/3*x.y 25+260*x.a^2*x.b
#print axioms corrB2
def errB2g0 (x : Upper.Raw K) (_μ _t _c _s _r : K) :=
  -(x.z*x.z*x.y 30*x.y 30*x.y 29*(77/384))
    +x.z*x.z*x.y 30*x.y 27*(5/24)
    -x.b*x.y 30*x.y 30*x.z*x.z*(75/16)
    +x.b*x.y 28*(15)
    -x.a*x.z*x.y 30*x.y 29*(49/24)
    +x.a*x.z*x.y 27*(7/3)
    +x.a*x.b*x.z*x.y 30*(5)
    +x.a*x.a*x.b*(260)

theorem smallB2g0 (h : Radius v μ A B x t c s r) :
    Tiny v μ B (errB2g0 x μ t c s r) := by
  have x0 := (((Radius.z v x)).mul (Radius.z v x)).tiny h.cond.b02 (by ac_rfl)
  have h0 : v (77/384:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 77 384 (by decide) (by decide)
  have h1 : v (5/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 5 24 (by decide) (by decide)
  have x1 := (h.b).tiny h.cond.b1 (by ac_rfl)
  have h2 : v (75/16:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 75 16 (by decide) (by decide)
  have h3 : v 15≤1 := by simpa only [Nat.cast_ofNat] using (h.num 15 (by decide)).le
  have x2 := ((h.a).mul (Radius.z v x)).tiny h.cond.b11 (by ac_rfl)
  have h4 : v (49/24:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 49 24 (by decide) (by decide)
  have h5 : v (7/3:K)≤1 := by simpa only [Nat.cast_ofNat] using h.rational 7 3 (by decide) (by decide)
  have x3 := (((h.a).mul h.b).mul (Radius.z v x)).tiny h.cond.b111 (by ac_rfl)
  have h6 : v 5≤1 := by simpa only [Nat.cast_ofNat] using (h.num 5 (by decide)).le
  have x4 := (((h.a).mul h.a).mul h.b).tiny h.cond.b21 (by ac_rfl)
  have h7 : v 260≤1 := by simpa only [Nat.cast_ofNat] using (h.num 260 (by decide)).le
  unfold errB2g0
  exact ((((((((((((x0).right (h.label 30)).right (h.label 30)).right (h.label 29)).right h0).neg).add
    ((((x0).right (h.label 30)).right (h.label 27)).right h1)).sub
    ((((((x1).right (h.label 30)).right (h.label 30)).right h.cond.label.le).right h.cond.label.le).right h2)).add
    (((x1).right (h.label 28)).right h3)).sub
    ((((x2).right (h.label 30)).right (h.label 29)).right h4)).add
    (((x2).right (h.label 27)).right h5)).add
    (((x3).right (h.label 30)).right h6)).add
    ((x4).right h7)

#print axioms errB2g0
#print axioms smallB2g0
def keepB2 (x : Upper.Raw K) (_μ _t _c _s _r : K) :=
  7/24*x.y 29*x.y 28+5/2*x.y 29*x.a^2- 1/3*x.y 25

theorem filterB2 [CharZero K] (h : Radius v μ A B x t c s r) :
    Tiny v μ B (corrB2 x μ t c s r-keepB2 x μ t c s r) := by
  rw [show corrB2 x μ t c s r-keepB2 x μ t c s r=
      errB2g0 x μ t c s r by
        unfold corrB2 keepB2 errB2g0
        ring]
  exact smallB2g0 h

#print axioms keepB2
#print axioms filterB2

theorem clearB2 [CharZero K] (x : Upper.Raw K) (μ t c s r A B : K) (ha : A≠0) (hb : B≠0) :
    valueB2 (sample x μ t c s r A B)=3*((mainB2 x μ t c s r+μ*keepB2 x μ t c s r)/B) := by
  simp only [valueB2,sample,mainB2,keepB2]
  field_simp
  ring

theorem estimateB2 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (h : Data v μ δ I J x Y T V W P L)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (ai : v A≤I) :
    v (μ^1*(3*(Upper.d2 V W L))/B-valueB2 (sample x μ t c s r A B))<1 := by
  have p : Mark v μ δ I J 7 (Upper.d2 V W L) (mainB2 x μ t c s r) (corrB2 x μ t c s r) := h.d2
  exact p.coefficient (pair_right k.cond.a ai ab) hb (filterB2 k) (clearB2 x μ t c s r A B ha hb) h.three

#print axioms clearB2
#print axioms estimateB2

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
