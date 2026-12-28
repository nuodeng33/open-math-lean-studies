import FirstPeakOcticMidOrient

/-! The explicit middle-center equations applied to the actual projected point rule out the interchanged axis. The high coordinates can therefore be read in the original gauge. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge IsLocalRing Semilinear StagesB MF25.BGenericSquare
open Tail Residual Residual.Paired
open Jet (Integral reduce integralPoint)
variable {R : Type} [Field R] [CharZero R] {z : Point R}

structure Center (z : Point R) : Prop where
  q : z.c=1
  p : z.t= -4/3
  P : z.P=0
  Q : z.Q≠0
  g : z.g≠0
  a : z.a=0
  b : z.b=0
  f : z.f=0
  s : z.s=0
  r : z.g=2*z.r
  n : 3*z.n=4*z.Q*z.g
  e : z.v=0
  x : z.x=0
  u : z.u=0

theorem Center.nz (c : Center z) : z.n≠0 := by
  intro h
  have n := c.n
  rw [h,mul_zero] at n
  exact mul_ne_zero (mul_ne_zero (by norm_num) c.Q) c.g n.symm

theorem orient_center (l : Primary.Low z) (o : Jet.Oriented z)
    (domain : (z.t=1 ∧ z.c=0) ∨ z.c=1) (nz : Middle.D z.t z.c≠0)
    (read : z.c=1 → (z.g≠0 ∨ z.f≠0) → Residual.H z.a z.b z.n≠0 →
      z.v=z.x*Residual.H z.a z.b z.n ∧ Primary.High z) : Center z := by
  rcases o with ⟨d,a⟩|⟨p,q,s,a⟩
  · have y := Primary.normalized l d
    have g := Middle.nonzero y a
    have f := Primary.quotient l d (fun h => read h (.inl g))
    obtain ⟨c,t,p,j,_,u,v,b,s,r,n,e⟩ := Middle.projected y f a domain nz
    have hn : z.n≠0 := by
      intro k
      rw [k,mul_zero] at n
      exact mul_ne_zero (mul_ne_zero (by norm_num) j) g n.symm
    have m : Residual.H z.a z.b z.n≠0 := by simpa [Residual.H,u] using hn
    have k := read c (.inl g) m
    have x := (mul_eq_zero.mp (k.1.symm.trans e)).resolve_right m
    refine ⟨c,t,p,j,g,u,v,b,s,r,n,e,x,?_⟩
    have eq : Primary.row2 z=0 := k.2 2 (by unfold Primary.highOrder;decide)
    have i : 54*z.g*z.u=0 := by
      unfold Primary.row2 at eq
      rw [x,c,d] at eq
      linear_combination eq
    exact (mul_eq_zero.mp i).resolve_left (mul_ne_zero (by norm_num) g)
  have y := Primary.flip l p q s
  have r := Primary.normalized y rfl
  have g : z.f≠0 := Middle.nonzero r a
  have h : Residual.H z.b z.a z.n=Residual.H z.a z.b z.n := by unfold Residual.H;ring
  have i := Primary.quotient y rfl (by
    intro c j
    change Residual.H z.b z.a z.n≠0 at j
    rw [h] at j
    have t := read c (.inr g) j
    refine ⟨?_,Primary.reverse_high t.2 p q⟩
    change z.v=z.x*Residual.H z.b z.a z.n
    rw [h];exact t.1)
  have bad : (0:R)≠0 := (Middle.projected r i a domain nz).2.2.2.1
  exact False.elim (bad rfl)

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)] {q : FirstPlaces} {σ : FirstEmb K}
    {ρ a b : K} {s : PairScale K} {k : Reserve A.ValueGroup}

theorem Ratios.domain (hs : supports A.valuation q σ) (hf : Odd (firstInertia q))
    (hd : (Peak.inputAt (original K σ) ρ).d=1)
    (h : Ratios A (Peak.inputAt (original K σ) ρ) s) :
    ((red A s.p=1 ∧ red A s.q=0) ∨ red A s.q=1) ∧
      Middle.D (red A s.p) (red A s.q)≠0 := by
  rw [h.readp,h.readq,Critical.firstRatio,Critical.secondRatio]
  rcases le_or_gt (A.valuation (Critical.ratio (Peak.inputAt (original K σ) ρ))) 1 with e|e
  · rw [ite_eq_left e,ite_eq_left e]
    exact ⟨.inr rfl,Critical.determinant hs hf hd e⟩
  rw [ite_eq_right e.not_ge,ite_eq_right e.not_ge]
  exact ⟨.inl ⟨rfl,rfl⟩,by norm_num [Middle.D]⟩

theorem limit (hc : CenteredAtZero A.valuation) (hs : supports A.valuation q σ)
    (hf : Odd (firstInertia q)) (t : Ratios A (Peak.inputAt (original K σ) ρ) s)
    (h : Profile A (targetAt (original K σ) ρ) (Peak.inputAt (original K σ) ρ) ρ (parameter K) s k)
    (d : k.d≤k.a*k.b) (e : A.valuation a=k.a) (j : A.valuation b=k.b) :
    let z := point (s.gauge a b) (raw (targetAt (original K σ) ρ) (Peak.inputAt (original K σ) ρ))
    Integral A z ∧ Center (reduce A z) := by
  intro z
  have p : k.Pair (A.valuation a) (A.valuation b) := by rw [e,j];exact k.standard d
  obtain ⟨u,l⟩ := h.control hc p
  have i : Integral A (clip z) := h.view.integral p
  have o : Jet.Oriented (reduce A z) := (h.view.vanish p).orientation d e j
  obtain ⟨dom,ns⟩ := t.domain hs hf h.hd
  have v54 : A.valuation 54=1 := by simpa using hc.integer_unit 54 (by decide)
  have eq : z.v=z.x*Residual.H z.a z.b z.n := top_product _ _ _
  have high := lift_high i eq u.upper v54
  have c := orient_center (unclip (w:=z) l) o dom ns (by
    intro a f m
    have x := high a f m
    exact ⟨top_visible x.1 eq,x.2⟩)
  have nz : Residual.H (red A z.a) (red A z.b) (red A z.n)≠0 := by
    change Residual.H (reduce A z).a (reduce A z).b (reduce A z).n≠0
    simpa [Residual.H,c.a] using c.nz
  exact ⟨(high c.q (.inl c.g) nz).1,c⟩

#print axioms Center.nz
#print axioms orient_center
#print axioms Ratios.domain
#print axioms limit
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! Choose representatives in the existing valued field so that the two surviving normalized coefficients equal one exactly. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge IsLocalRing Semilinear StagesB MF25.BGenericSquare
open Tail Residual Residual.Paired
open Jet (Integral reduce integralPoint)
variable {K : Type} [Field K] {A : ValuationSubring K} {x : ℕ → K}
    {ρ a b : K} {s : PairScale K} {k : Reserve A.ValueGroup}

structure Aligned {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (x : ℕ → K) (s : PairScale K)
    (a b : K) (k : Reserve Γ) : Prop where
  av : v a=k.a
  bv : v b=k.b
  base : k.a=k.m*k.r^6
  mass : k.a*k.b=k.r^5*k.w
  strict : k.b<k.r^3
  unit : v s.p=1
  q : s.q=1
  aeq : a=s.m*forceQ x
  beq : b=s.m*x 4

variable [CharZero (ResidueField A)]

theorem adjust (h : Setup A.valuation x s k)
    (e : A.valuation a=k.a) (j : A.valuation b=k.b)
    (i : Integral A (point (s.gauge a b) x)) (c : Center (reduce A (point (s.gauge a b) x)))
    (r : red A s.q=1 → s.q=1) :
    Aligned A.valuation x s (s.m*forceQ x) (s.m*x 4) k := by
  let v := A.valuation
  have vn := unit_read (reads.of_le i.iN) c.nz
  have q := unit_read (reads.of_le i.iQ) c.Q
  have g : v (s.m*x 4/b)=1 := unit_read (reads.of_le i.ig) c.g
  have p := (red_vanish i.iP).mp c.P
  have u : v s.p=1 := unit_read (reads.of_le i.it) (ne_of_eq_of_ne c.p (by norm_num))
  obtain ⟨n,P,Q,_,_⟩ := h.sizes (a:=a) (b:=b)
  have z : k.r^5*k.w/(v a*v b)=1 := n.symm.trans vn
  have f : k.m*k.r^6/v a=1 := Q.symm.trans q
  have t : k.m*v b^2/v a<1 := P.symm.trans_lt p
  rw [e,j] at z t
  rw [e] at f
  rw [map_div₀,j] at g
  have na := (div_eq_one_iff_eq k.a0.ne').mp f
  have ma := (div_eq_one_iff_eq (mul_pos k.a0 k.b0).ne').mp z
  refine ⟨by rw [map_mul,h.m,h.Q,na],(div_eq_one_iff_eq k.b0.ne').mp g,
    na.symm,ma.symm,?_,u,r c.q,rfl,rfl⟩
  rw [div_lt_one₀ k.a0,←na,mul_lt_mul_iff_right₀ k.m0] at t
  by_contra! b0
  have y := pow_le_pow_left₀ zero_le b0 2
  rw [←pow_mul] at y
  exact t.not_ge y

variable [CharZero K] [Algebra PencilField K]
    {q : FirstPlaces} {σ : FirstEmb K}

theorem aligned [IsAlgClosed K] (hc : CenteredAtZero A.valuation)
    (hs : supports A.valuation q σ) (hf : Odd (firstInertia q))
    (t : Ratios A (Peak.inputAt (original K σ) ρ) s)
    (h : Profile A (targetAt (original K σ) ρ) (Peak.inputAt (original K σ) ρ) ρ (parameter K) s k) :
    let y := targetAt (original K σ) ρ
    let w := Peak.inputAt (original K σ) ρ
    let X := raw y w
    let a0 := s.m*forceQ X
    let b0 := s.m*X 4
    let z := point (s.gauge a0 b0) X
    Aligned A.valuation X s a0 b0 k ∧ Integral A z ∧ Center (reduce A z) := by
  have d := h.sufficient hc
  obtain ⟨a0,e⟩ := A.valuation_surjective k.a
  obtain ⟨b0,j⟩ := A.valuation_surjective k.b
  obtain ⟨i,c⟩ := limit hc hs hf t h d e j
  have b := adjust h.view e j i c t.unit
  exact ⟨b,limit hc hs hf t h d b.av b.bv⟩

#print axioms adjust
#print axioms aligned
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
