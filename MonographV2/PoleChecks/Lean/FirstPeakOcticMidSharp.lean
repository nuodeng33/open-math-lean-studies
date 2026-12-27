import FirstPeakOcticMidOnlyLow

/-! The first limit does not require enlargement of either direction. If a triple is lost, the low equations force both mixed coefficients into the maximal ideal, contradicting selection of the enlarged product. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge IsLocalRing Semilinear StagesB MF25.BGenericSquare
open Tail Residual Residual.Paired
variable {K : Type} [Field K] {A : ValuationSubring K} {x : ℕ → K}
    {s : PairScale K} {a b : K} {k : Reserve A.ValueGroup}

theorem triple_zero {u f z : K} (p : 0<A.valuation a)
    (h : triple A.valuation s.m s.q u f z≤A.valuation a) :
    red A (u/a)=0 ∧ red A (s.m*f/a)=0 ∧ red A (s.q*s.m^2*z/a)=0 ↔
    triple A.valuation s.m s.q u f z<A.valuation a := by
  obtain ⟨i,j,l⟩ := three (s:=s) (u:=u) (f:=f) (z:=z) p h
  rw [red_vanish i,red_vanish j,red_vanish l]
  simp only [triple,map_div₀,div_lt_one₀ p,max_lt_iff]

structure Vanish (u : Point (ResidueField A)) (a b : K) (k : Reserve A.ValueGroup) : Prop where
  even : u.a=0 ∧ u.f=0 ∧ u.s=0 ↔ k.u<A.valuation a
  odd : u.b=0 ∧ u.g=0 ∧ u.r=0 ↔ k.v<A.valuation b
  P : u.P=0 ↔ k.m*A.valuation b^2<A.valuation a
  Q : u.Q=0 ↔ k.m*k.r^6<A.valuation a
  L : u.L=0 ↔ k.m*k.W*A.valuation a^2<A.valuation b
  Z : u.Z=0 ↔ k.m*k.r^6<A.valuation a
  both : u.v=0 → u.n=0 → k.d<A.valuation a*A.valuation b

theorem Setup.vanish (h : Setup A.valuation x s k)
    (p : k.Pair (A.valuation a) (A.valuation b)) :
    Vanish (shadow A s x a b) a b k := by
  let v := A.valuation
  have u := h.integral p
  obtain ⟨n,P,Q,Z,L⟩ := h.sizes (a:=a) (b:=b)
  have pos := mul_pos p.a0 p.b0
  constructor
  · rw [←h.u]
    exact triple_zero (s:=s) (u:=x 1) (f:=x 3) (z:=x 9) p.a0 (h.u.trans_le p.au)
  · rw [←h.r]
    exact triple_zero (s:=s) (u:=x 2) (f:=x 4) (z:=x 10) p.b0 (h.r.trans_le p.bv)
  · refine (red_vanish u.iP).trans ?_
    change A.valuation (point (s.gauge a b) x).P < 1 ↔ _
    rw [P,div_lt_one₀ p.a0]
  · refine (red_vanish u.iQ).trans ?_
    change A.valuation (point (s.gauge a b) x).Q < 1 ↔ _
    rw [Q,div_lt_one₀ p.a0]
  · refine (red_vanish u.iL).trans ?_
    change A.valuation (point (s.gauge a b) x).L < 1 ↔ _
    rw [L,div_lt_one₀ p.b0]
  · refine (red_vanish u.iZ).trans ?_
    change A.valuation (point (s.gauge a b) x).Z < 1 ↔ _
    rw [Z,div_lt_one₀ p.a0]
  intro e j
  have f : v (s.m*x 42/(a*b))<1 := (red_vanish u.iv).mp e
  have g : v (x 13/(a*b))<1 := (red_vanish u.iN).mp j
  rw [map_div₀,map_mul _ a b,div_lt_one₀ pos] at f g
  rw [←h.d]
  exact max_lt g f

variable [CharZero K] [Algebra PencilField K] {y : K[X]} {w : RowInput K} {ρ l : K}

theorem Profile.sufficient [IsAlgClosed K] (h : Profile A y w ρ l s k)
    (hc : CenteredAtZero A.valuation) : k.d≤k.a*k.b := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  by_contra! m
  obtain ⟨δ,e⟩ := Reserve.root_size A k.d
  obtain ⟨i,j,q,t,g,f,miss⟩ := k.expand m e
  obtain ⟨a,ea⟩ := A.valuation_surjective i
  obtain ⟨b,eb⟩ := A.valuation_surjective j
  rw [←ea,←eb] at q t g f miss
  have r := (h.control hc q).2
  have z := h.view.vanish q
  have o := Primary.collapse r (z.P.mpr g) (z.L.mpr f)
  apply t.le.not_gt
  suffices p : (shadow A s (raw y w) a b).v=0 ∧ (shadow A s (raw y w) a b).n=0 from
    z.both p.1 p.2
  apply o
  rcases miss with ⟨j,k⟩|j
  · obtain ⟨a0,f0,s0⟩ := z.even.mpr j
    exact .inl ⟨a0,f0,s0,z.Q.mpr k,z.Z.mpr k⟩
  exact .inr (z.odd.mpr j)

#print axioms triple_zero
#print axioms Setup.vanish
#print axioms Profile.sufficient
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
