import SecondPoleLinkPeakEightDepthHeads
import SecondPoleLinkPeakExtraTurnLimit
import SecondPoleLinkPeakExtraForceTail
import SecondPoleLinkPeakExtraShiftMinor
import SecondPoleLinkMiddleRange

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
variable {R S : Type} [CommRing R] [CommRing S]

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Δ δ J : Γ}

variable {d : DeepOctic.Input K} {A B μ t c τ : K}
  {I : Γ} {Q D E F : ℕ→K}

local notation "w₀" => sample d.z μ t c d.s d.r A B


structure Models (v : Valuation K Γ) (d : DeepOctic.Input K)
    (A B μ t c τ : K) (δ I J : Γ) (Q D E F : ℕ→K) : Prop where
  na : A≠0
  nb : B≠0
  nm : μ≠0
  nt : τ≠0
  ts : v τ<1
  short : v A≤1
  speed : δ<v τ
  ai : v A≤I
  bj : v B≤J
  ab : δ*I*J≤v A*v B
  ua : v d.z.a≤v τ*v A
  ub : v d.z.b≤v τ*v B
  ud : v (μ*d.z.d)≤v τ
  ux : v (μ*d.x)≤v τ
  uu : v (μ^2*d.u)≤v τ
  hbound : v (d.H/(A*B))≤1
  jbound : v (μ*d.j/(A*B))<1
  data : Upper.Source d.z d.Y d.T d.V d.W d.P d.L
  pair : Upper.Equations d.z d.V d.W d.P d.L d.x d.u d.s d.r
  top : d.H*d.x^2=6*d.k+6*d.x*d.j
  last : 3*d.k-2*d.z.f*d.z.g=3*Window.Source.reduced ⟨d.z.a,d.z.b,d.z.d,d.z.z,d.z.y⟩
  third : 3*d.m0+3*d.m1*d.x+3*d.m2*d.x^2+(1920*d.z.a*d.z.b-8*d.H)*d.x^3+
        (24*d.j+72*(d.z.a*d.z.g+d.z.b*d.z.f)-12*(d.x*d.H))*d.u-
        d.x*(-120*(d.z.a*d.r+d.z.b*d.s))=0
  low : Lower d.Y d.T d.V d.W d.P d.L d.O t c d.s d.r
  tail : Final.Tail d.T d.V d.P Q
  link : Front.Relation d.Y d.T Q d.O
  chain : Chain d.V d.W Q D E F d.Z
  box : Data v μ δ I J d.z d.Y d.T d.V d.W d.P d.L
  band : Band v μ δ I J t c d.s d.r
  radius : Radius v μ (v A) (v B) d.z t c d.s d.r

variable (h : Models v d A B μ t c τ δ I J Q D E F)
include h

theorem Models.p : 0<v τ := v.pos_iff.mpr h.nt

theorem Models.wide : Narrow v μ (v A) (v B) d.z (v τ) :=
  h.radius.narrow (h.box.scale.mu.trans_lt h.speed) h.short h.ub h.ud

theorem Models.small : v τ^2≤v τ := by rw [sq];exact mul_le_of_le_one_left zero_le h.ts.le

theorem Models.zero [CharZero K] (j : Bool) : v (row0 j w₀ (μ*d.x) (μ^2*d.u))<v τ := by
  let x : Window.Input K := ⟨d.z.a,d.z.b,d.z.d,d.z.z,d.z.y⟩
  have z := h.radius.cond
  have m := h.box.scale.mu.trans_lt h.speed
  have r : Window.Directional v μ (v A) (v B) (v τ) x :=
    ⟨mul_pos z.a z.b,h.p,h.ts,m.le,h.ua,h.ub,h.short,z.label.le,h.radius.label,h.radius.num,
      z.target,z.second,z.first,h.ud⟩
  have s : v (μ^2*Window.Source.reduced x/(A*B))<v τ := by
    rw [map_div₀,div_lt_iff₀ (v.pos_iff.mpr (mul_ne_zero h.na h.nb)),map_mul v A]
    exact r.minor
  have h2 : v 2=1 := by simpa only [Nat.cast_ofNat] using h.radius.num 2 (by decide)
  have h6 : v 6=1 := by simpa only [Nat.cast_ofNat] using h.radius.num 6 (by decide)
  have a := first (mul_ne_zero h.na h.nb) h.p h.ts h.ux h.hbound h.jbound s h2 h6 h.top h.last
  rw [show row0 j w₀ (μ*d.x) (μ^2*d.u)=2*μ^2*d.z.f*d.z.g/(A*B) by
    simp only [row0,sample];ring]
  exact a

theorem Models.four [CharZero K] (j : Bool) : v (row4 j w₀ (μ*d.x) (μ^2*d.u))<v τ :=
  sharp4 h.na h.nb h.wide h.speed h.radius h.ab h.low h.link h.box h.band

theorem Models.five [CharZero K] (j : Bool) : v (row5 j w₀ (μ*d.x) (μ^2*d.u))<v τ := by
  cases j
  · exact sharp5 h.na h.nb h.wide h.speed h.radius h.ab h.bj h.low h.link h.box h.band
  exact sharp6 h.na h.nb h.wide h.speed h.radius h.ab h.ai h.low h.link h.box h.band

theorem Models.seven [CharZero K] (j : Bool) : v (row7 j w₀ (μ*d.x) (μ^2*d.u))<v τ :=
  sharp7 h.na h.nb h.wide h.speed h.radius h.ab h.low h.link h.box h.band

theorem Models.eight [CharZero K] (j : Bool) : v (row8 j w₀ (μ*d.x) (μ^2*d.u))<v τ := by
  cases j
  · exact sharp8 h.na h.nb h.wide h.speed h.radius h.ab h.bj h.low h.tail h.link h.box h.band
  exact sharp9 h.na h.nb h.wide h.speed h.radius h.ab h.ai h.low h.tail h.link h.box h.band

#print axioms Models
#print axioms Models.p
#print axioms Models.wide
#print axioms Models.small
#print axioms Models.zero
#print axioms Models.four
#print axioms Models.five
#print axioms Models.seven
#print axioms Models.eight
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
variable {R S : Type} [CommRing R] [CommRing S]

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Δ δ J : Γ}

variable {d : DeepOctic.Input K} {A B μ t c τ : K}
  {I : Γ} {Q D E F : ℕ→K}

local notation "w₀" => sample d.z μ t c d.s d.r A B

variable [CharZero K] (h : Models v d A B μ t c τ δ I J Q D E F)
include h


theorem Models.forceA
    (e : Force.Direct v (μ/τ) d.z)
    (unit : v μ*v d.z.z=v A) :
    v (row1 false w₀ (μ*d.x) (μ^2*d.u))<v τ^2 := by
  have h0 : v (μ^3*(3*(Upper.c0 d.V d.P))/A-(-3*(w₀).L*(w₀).d^2))<v τ^2 := by
    rw [show μ^3*(3*(Upper.c0 d.V d.P))/A-(-3*(w₀).L*(w₀).d^2)=
        μ^3*(3*(Upper.c0 d.V d.P))/A+3*(w₀).L*(w₀).d^2 by ring]
    exact Force.direct h.data t c d.s d.r e h.nt h.nm h.na unit
  have h1 := sharpA1 h.na h.nb h.box h.wide h.speed h.radius h.ab h.bj
  have h2 := estimateA2 h.na h.nb h.box h.radius h.ab h.bj
  have row : 3*Upper.c0 d.V d.P+d.x*(3*Upper.c1 d.V d.W d.L)+
      d.x^2*(3*Upper.c2 d.V d.W d.L)+d.x^3*(-24*d.z.a)+(3*d.z.f)*d.u-d.x*(3*d.s)=0 := by
    linear_combination 3*h.pair.1
  have u := approx _ _ _ h.na h.ux h.p (sq _).symm.le le_rfl h0 h1 h2 row
  change v (-3*(w₀).L*(w₀).d^2+μ*d.x*valueA1 w₀+(μ*d.x)^2*valueA2 w₀-
    24*(μ*d.x)^3*(w₀).a-3*(μ*d.x)*(w₀).s+3*(μ^2*d.u)*(w₀).f)<_
  convert u using 2
  simp only [sample]
  ring

#print axioms Models.forceA

theorem Models.forceB
    (e : Force.Exchanged v (μ/τ) d.z)
    (unit : v μ=v B) :
    v (row1 true w₀ (μ*d.x) (μ^2*d.u))<v τ^2 := by
  have h0 : v (μ^3*(3*(Upper.d0 d.V d.P))/B-((w₀).P*(w₀).f^2-3*(w₀).Q*(w₀).d^2))<v τ^2 := by
    rw [show μ^3*(3*(Upper.d0 d.V d.P))/B-((w₀).P*(w₀).f^2-3*(w₀).Q*(w₀).d^2)=
        μ^3*(3*(Upper.d0 d.V d.P))/B-(w₀).P*(w₀).f^2+3*(w₀).Q*(w₀).d^2 by ring]
    exact Force.exchanged h.data t c d.s d.r e h.nt h.nm h.na h.nb unit
  have h1 := sharpB1 h.na h.nb h.box h.wide h.speed h.radius h.ab h.ai
  have h2 := estimateB2 h.na h.nb h.box h.radius h.ab h.ai
  have row : 3*Upper.d0 d.V d.P+d.x*(3*Upper.d1 d.V d.W d.P d.L)+
      d.x^2*(3*Upper.d2 d.V d.W d.L)+d.x^3*(-24*d.z.b)+(3*d.z.g)*d.u-d.x*(3*d.r)=0 := by
    linear_combination 3*h.pair.2
  have u := approx _ _ _ h.nb h.ux h.p (sq _).symm.le le_rfl h0 h1 h2 row
  change v ((w₀).P*(w₀).f^2-3*(w₀).Q*(w₀).d^2+μ*d.x*valueB1 w₀+(μ*d.x)^2*valueB2 w₀-
    24*(μ*d.x)^3*(w₀).b-3*(μ*d.x)*(w₀).r+3*(μ^2*d.u)*(w₀).g)<_
  convert u using 2
  simp only [sample]
  ring

#print axioms Models.forceB

theorem Models.linearA :
    v (row2 true w₀ (μ*d.x) (μ^2*d.u))<v τ := by
  have h0 := sharpA0 h.na h.nb h.box h.wide h.speed h.radius h.ab h.bj
  have h1 := estimateA1 h.na h.nb h.box h.radius h.ab h.bj
  have h2 := estimateA2 h.na h.nb h.box h.radius h.ab h.bj
  have row : 3*Upper.c0 d.V d.P+d.x*(3*Upper.c1 d.V d.W d.L)+
      d.x^2*(3*Upper.c2 d.V d.W d.L)+d.x^3*(-24*d.z.a)+(3*d.z.f)*d.u-d.x*(3*d.s)=0 := by
    linear_combination 3*h.pair.1
  have u := approx _ _ _ h.na h.ux h.p (mul_one _).le h.small h0 h1 h2 row
  change v (valueA0 w₀+μ*d.x*valueA1 w₀+(μ*d.x)^2*valueA2 w₀-
    24*(μ*d.x)^3*(w₀).a-3*(μ*d.x)*(w₀).s+3*(μ^2*d.u)*(w₀).f)<_
  convert u using 2
  simp only [sample]
  ring

#print axioms Models.linearA

theorem Models.linearB :
    v (row2 false w₀ (μ*d.x) (μ^2*d.u))<v τ := by
  have h0 := sharpB0 h.na h.nb h.box h.wide h.speed h.radius h.ab h.ai
  have h1 := estimateB1 h.na h.nb h.box h.radius h.ab h.ai
  have h2 := estimateB2 h.na h.nb h.box h.radius h.ab h.ai
  have row : 3*Upper.d0 d.V d.P+d.x*(3*Upper.d1 d.V d.W d.P d.L)+
      d.x^2*(3*Upper.d2 d.V d.W d.L)+d.x^3*(-24*d.z.b)+(3*d.z.g)*d.u-d.x*(3*d.r)=0 := by
    linear_combination 3*h.pair.2
  have u := approx _ _ _ h.nb h.ux h.p (mul_one _).le h.small h0 h1 h2 row
  change v (valueB0 w₀+μ*d.x*valueB1 w₀+(μ*d.x)^2*valueB2 w₀-
    24*(μ*d.x)^3*(w₀).b-3*(μ*d.x)*(w₀).r+3*(μ^2*d.u)*(w₀).g)<_
  convert u using 2
  simp only [sample]
  ring

#print axioms Models.linearB

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
variable {R S : Type} [CommRing R] [CommRing S]

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Δ δ J : Γ}

variable {d : DeepOctic.Input K} {A B μ t c τ : K}
  {I : Γ} {Q D E F : ℕ→K}

local notation "w₀" => sample d.z μ t c d.s d.r A B

variable [CharZero K] (h : Models v d A B μ t c τ δ I J Q D E F)
include h


omit [CharZero K] in
theorem Models.fractionA : v (d.z.a/A)<1 := by
  rw [map_div₀,div_lt_one₀ (v.pos_iff.mpr h.na)]
  exact h.ua.trans_lt (mul_lt_of_lt_one_left (v.pos_iff.mpr h.na) h.ts)

omit [CharZero K] in
theorem Models.fractionB : v (d.z.b/B)<1 := by
  rw [map_div₀,div_lt_one₀ (v.pos_iff.mpr h.nb)]
  exact h.ub.trans_lt (mul_lt_of_lt_one_left (v.pos_iff.mpr h.nb) h.ts)

omit [CharZero K] in
theorem Models.mix {a b : K} (ha : v a≤v A) (hb : v b≤v B) :
    v ((d.z.a*b+d.z.b*a)/(A*B))<1 := by
  rw [show (d.z.a*b+d.z.b*a)/(A*B)=d.z.a/A*(b/B)+d.z.b/B*(a/A) by ring]
  apply v.map_add_lt
  · rw [map_mul,map_div₀ v b B]
    exact (mul_le_of_le_one_right zero_le ((div_le_one₀ (v.pos_iff.mpr h.nb)).mpr hb)).trans_lt
      h.fractionA
  rw [map_mul,map_div₀ v a A]
  exact (mul_le_of_le_one_right zero_le ((div_le_one₀ (v.pos_iff.mpr h.na)).mpr ha)).trans_lt
    h.fractionB

omit [CharZero K] in
theorem Models.cubic : v ((1920*d.z.a*d.z.b-8*d.H)/(A*B))≤1 := by
  have c : v 1920=1 := by simpa only [Nat.cast_ofNat] using h.radius.num 1920 (by decide)
  have b : v 8=1 := by simpa only [Nat.cast_ofNat] using h.radius.num 8 (by decide)
  rw [show (1920*d.z.a*d.z.b-8*d.H)/(A*B)=
    1920*(d.z.a/A)*(d.z.b/B)-8*(d.H/(A*B)) by ring]
  apply v.map_sub_le
  · rw [map_mul,map_mul v 1920,c,one_mul]
    exact (mul_le_of_le_one_right zero_le h.fractionB.le).trans h.fractionA.le
  rw [map_mul,b,one_mul]
  exact h.hbound

omit [CharZero K] in
theorem Models.vertical :
    v (μ*(24*d.j+72*(d.z.a*d.z.g+d.z.b*d.z.f)-12*(d.x*d.H))/(A*B))<1 := by
  have p : v 24=1 := by simpa only [Nat.cast_ofNat] using h.radius.num 24 (by decide)
  have q : v 72=1 := by simpa only [Nat.cast_ofNat] using h.radius.num 72 (by decide)
  have l : v 12=1 := by simpa only [Nat.cast_ofNat] using h.radius.num 12 (by decide)
  rw [show μ*(24*d.j+72*(d.z.a*d.z.g+d.z.b*d.z.f)-12*(d.x*d.H))/(A*B)=
    24*(μ*d.j/(A*B))+72*((d.z.a*(μ*d.z.g)+d.z.b*(μ*d.z.f))/(A*B))-
      12*(μ*d.x*(d.H/(A*B))) by ring]
  apply v.map_sub_lt
  · apply v.map_add_lt
    · rw [map_mul,p,one_mul]
      exact h.jbound
    rw [map_mul,q,one_mul]
    exact h.mix h.radius.f.le h.radius.g.le
  rw [map_mul,l,one_mul,map_mul]
  exact (mul_le_of_le_one_right zero_le h.hbound).trans_lt (h.ux.trans_lt h.ts)

omit [CharZero K] in
theorem Models.lateral :
    v (μ^2*(-120*(d.z.a*d.r+d.z.b*d.s))/(A*B))<1 := by
  have p : v 120=1 := by simpa only [Nat.cast_ofNat] using h.radius.num 120 (by decide)
  rw [show μ^2*(-120*(d.z.a*d.r+d.z.b*d.s))/(A*B)=
    -120*((d.z.a*(μ^2*d.r)+d.z.b*(μ^2*d.s))/(A*B)) by ring,
    map_mul,v.map_neg,p,one_mul]
  exact h.mix h.radius.s.le h.radius.r.le

theorem Models.three (j : Bool) (bound : v (valueM2 w₀)≤1) :
    v (row3 j w₀ (μ*d.x) (μ^2*d.u))<v τ := by
  have h0 := sharpM0 h.na h.nb h.chain h.link h.box h.wide h.speed h.radius h.ab
  have h1 := estimateM1 h.na h.nb h.chain h.link h.box h.radius h.ab
  have h2 := estimateM2 h.na h.nb h.chain h.link h.box h.radius h.ab
  have row : 3*d.m0+d.x*(3*d.m1)+d.x^2*(3*d.m2)+d.x^3*(1920*d.z.a*d.z.b-8*d.H)+
      (24*d.j+72*(d.z.a*d.z.g+d.z.b*d.z.f)-12*(d.x*d.H))*d.u-
      d.x*(-120*(d.z.a*d.r+d.z.b*d.s))=0 := by
    linear_combination h.third
  have u := approx _ _ _ (mul_ne_zero h.na h.nb) h.ux h.p (mul_one _).le h.small h0 h1 h2 row
  exact mixed h.p h.ts h.ux h.uu bound h.cubic h.vertical h.lateral u

theorem Models.direct (bound : v (valueM2 w₀)≤1)
    (e : Force.Direct v (μ/τ) d.z) (unit : v μ*v d.z.z=v A) :
    Errors v (v τ) false w₀ (μ*d.x) (μ^2*d.u) :=
  ⟨h.zero _,h.forceA e unit,h.linearB,h.three _ bound,h.four _,h.five _,h.seven _,h.eight _⟩

theorem Models.exchanged (bound : v (valueM2 w₀)≤1)
    (e : Force.Exchanged v (μ/τ) d.z) (unit : v μ=v B) :
    Errors v (v τ) true w₀ (μ*d.x) (μ^2*d.u) :=
  ⟨h.zero _,h.forceB e unit,h.linearA,h.three _ bound,h.four _,h.five _,h.seven _,h.eight _⟩

#print axioms Models.fractionA
#print axioms Models.fractionB
#print axioms Models.mix
#print axioms Models.cubic
#print axioms Models.vertical
#print axioms Models.lateral
#print axioms Models.three
#print axioms Models.direct
#print axioms Models.exchanged
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
variable {R S : Type} [CommRing R] [CommRing S]

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Δ δ J : Γ}

variable {i : R →+* K} {j : Bool} {p : Point R} {A X U τ : K}
local notation "ρ" => IsLocalRing.residue R


/-- The second critical chart is read in the opposite order.
The same involution also places the active label in slot Q. -/
def orient (j : Bool) (w : Point R) : Point R :=
  if j then ⟨w.b,w.a,w.g,w.f,w.r,w.s,w.t,w.c,w.n,w.e,w.P,w.Q,w.L,w.d⟩
  else ⟨w.a,w.b,w.f,w.g,w.s,w.r,w.t,w.c,w.n,w.e,w.P,w.L,w.Q,w.d⟩

omit [CommRing R] in
theorem orient_twice (j : Bool) (w : Point R) : orient j (orient j w)=w := by
  cases j <;> rfl

theorem map_orient (i : R→+*S) (j : Bool) (w : Point R) :
    Point.map i (orient j w)=orient j (Point.map i w) := by
  cases j <;> rfl

def entries (i : R→+*K) (p : Point R) (A X U : K) : Fin 9→K :=
  ![i p.d,A,i p.a,i p.b,i p.f,i p.s,X,U,i p.e]

variable [IsLocalRing R]

structure Start (v : Valuation K Γ) (i : R→+*K) (j : Bool) (p : Point R) (A X U : K) : Prop where
  positive : 0<v (i p.d)
  small : v (i p.d)<1
  scale : v A<1
  a : v (i p.a)<1
  b : v (i p.b)<1
  f : v (i p.f)<1
  s : v (i p.s)<1
  x : v X<1
  u : v U<1
  e : v (i p.e)<1
  q : ρ p.Q≠0
  g : ρ p.g≠0
  t : ρ p.t≠0
  c : ρ p.c≠0
  column : v (i p.P)≤v A^2
  left : j=false → v A<v (i p.d)
  right : j=true → v (i p.P)=v A^2

structure Range (v : Valuation K Γ) (i : R→+*K) (p : Point R) (A X U τ : K) : Prop where
  nz : τ≠0
  small : v τ<1
  d : v (i p.d)≤v τ
  scale : v A≤v τ
  a : v (i p.a)≤v τ
  b : v (i p.b)≤v τ
  f : v (i p.f)≤v τ
  s : v (i p.s)≤v τ
  x : v X≤v τ
  u : v U≤v τ
  e : v (i p.e)≤v τ

theorem Start.low (h : Start v i j p A X U) (l : Fin 9) : v (entries i p A X U l)<1 := by
  fin_cases l
  · exact h.small
  · exact h.scale
  · exact h.a
  · exact h.b
  · exact h.f
  · exact h.s
  · exact h.x
  · exact h.u
  exact h.e

def motion (p : Point R) (r : Fin 9→R) (P : R) : Point R :=
  ⟨r 2,r 3,r 4,p.g,r 5,p.r,p.t,p.c,p.n,r 8,P,p.Q,p.L,r 0⟩

omit [IsLocalRing R] in
theorem track (n : τ≠0) (T P : R) (eT : i T=τ) (eP : i P=i p.P/τ^2)
    (r : Fin 9→R) (er : ∀ l, i (r l)=entries i p A X U l/τ) :
    Point.map i (bend j (motion p r P) T)=Point.map i (orient j p) ∧
    i (T*r 6)=X ∧ i (T*r 7)=U := by
  have a (l : Fin 9) : i (T*r l)=entries i p A X U l := by
    rw [map_mul,eT,er,mul_div_cancel₀ _ n]
  have b : i (T^2*P)=i p.P := by rw [map_mul,map_pow,eT,eP,mul_div_cancel₀ _ (pow_ne_zero _ n)]
  refine ⟨?_,a 6,a 7⟩
  rw [map_bend,map_orient]
  have aa (l : Fin 9) : i T*i (r l)=entries i p A X U l := by rw [←map_mul,a]
  have bb : i T^2*i P=i p.P := by rw [←map_pow,←map_mul,b]
  cases j <;> simp [bend,orient,Point.map,motion,aa,bb,entries]

#print axioms orient
#print axioms orient_twice
#print axioms map_orient
#print axioms entries
#print axioms Start
#print axioms Range
#print axioms Start.low
#print axioms motion
#print axioms track
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
variable {R S : Type} [CommRing R] [CommRing S]

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Δ δ J : Γ}

variable [IsLocalRing R]
variable {i : R →+* K} {j : Bool} {p : Point R} {A X U τ : K}
local notation "ρ" => IsLocalRing.residue R

variable (h : Start v i j p A X U) (hi : Function.Injective i) (hv : ∀ x, (∃ z, i z=x) ↔ v x≤1)
include h hi hv

/-- The leading system selects an actual norm equality. The pivot can
be any of the nine original entries, including the extra column A. -/
theorem Start.balance [CharZero (IsLocalRing.ResidueField R)]
    (run : ∀ τ, Range v i p A X U τ →
      Errors v (v τ) j (Point.map i (orient j p)) X U) :
    j=true ∧ v A=v (i p.d) := by
  let u := entries i p A X U
  have live : ∃ k, u k≠0 := ⟨0,v.pos_iff.mp h.positive⟩
  obtain ⟨τ,r,n,er,⟨k,hk⟩,m,⟨l,el⟩⟩ := select_column v i hi hv u live
  have sm : v τ<1 := el.trans_lt (h.low l)
  have wt : Range v i p A X U τ :=
    ⟨n,sm,m 0,m 1,m 2,m 3,m 4,m 5,m 6,m 7,m 8⟩
  have pos := v.pos_iff.mpr n
  obtain ⟨T,eT⟩ := (hv _).mpr sm.le
  have bound : v (i p.P/τ^2)≤1 := by
    rw [map_div₀,map_pow,div_le_one₀ (pow_pos pos _)]
    exact h.column.trans (pow_le_pow_left₀ zero_le wt.scale _)
  obtain ⟨P,eP⟩ := (hv _).mpr bound
  obtain ⟨z,xxx,uuu⟩ := track (j:=j) n T P eT eP r er
  have info := run τ wt
  rw [←z,←xxx,←uuu,←eT] at info
  have core := limits v i ρ (strict_zero v i hi hv) (by rwa [eT]) (by rwa [eT])
    j (motion p r P) (r 6) (r 7) info
  obtain ⟨force,empty⟩ := obstruction core h.q h.g h.t h.c
  change (if j then ρ P*(ρ p.g)^2 else 0)=ρ p.Q*(ρ (r 0))^2 at force
  change ρ (r 0)=0 → ρ (r 2)=0 ∧ ρ (r 3)=0 ∧ ρ (r 4)=0 ∧
    ρ (r 5)=0 ∧ ρ (r 8)=0 ∧ ρ (r 6)=0 ∧ ρ (r 7)=0 at empty
  have dg : ρ (r 0)≠0 := by
    intro d
    obtain ⟨a,b,f,s,e,x,y⟩ := empty d
    have t : ρ (r 1)=0 := by
      apply strict_zero v i hi hv
      rw [er,map_div₀,div_lt_one₀ pos]
      change v A<v τ
      rcases wt.scale.lt_or_eq with v0|v0
      · exact v0
      have jj : j=true := by
        cases eq : j
        · exact False.elim ((h.left eq).not_ge (wt.d.trans_eq v0.symm))
        rfl
      have nz : ρ P≠0 := by
        rw [residue_unit v i hi hv,eP,map_div₀,map_pow,h.right jj,v0,div_self (pow_pos pos 2).ne']
      rw [jj,d] at force
      simp [nz,h.g] at force
    apply hk
    fin_cases k
    · exact d
    · exact t
    · exact a
    · exact b
    · exact f
    · exact s
    · exact x
    · exact y
    exact e
  have eq : v (i p.d)=v τ := by
    have y := (residue_unit v i hi hv _).mp dg
    rw [er,map_div₀,div_eq_iff pos.ne',one_mul] at y
    exact y
  have nz := mul_ne_zero h.q (pow_ne_zero 2 dg)
  have r₀ : (if j then ρ P*(ρ p.g)^2 else 0)≠0 := fun e=>nz (force.symm.trans e)
  have jj : j=true := by
    cases u : j
    · simp [u] at r₀
    rfl
  have np : ρ P≠0 := by
    intro bad
    simp [jj,bad] at r₀
  have pv := (residue_unit v i hi hv _).mp np
  rw [eP,map_div₀,map_pow,h.right jj,div_eq_iff (pow_pos pos 2).ne',one_mul] at pv
  refine ⟨jj,?_⟩
  rw [eq]
  exact wt.scale.lt_or_eq.resolve_left fun lt=>(pow_lt_pow_left₀ lt zero_le (by decide : 2≠0)).ne pv

#print axioms Start.balance
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn
