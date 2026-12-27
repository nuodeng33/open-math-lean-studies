import FirstPeakOcticMidExpand
import FirstPeakOcticMidPrimaryApply
import FirstPeakOcticMidTurn

/-! Package the measured two projective ratios, the six physical direction bounds and the three auxiliary columns independently of the two normalizing representatives. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge Residual.Paired
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {x : ℕ → K} {k : Reserve Γ}

structure PairScale (K : Type) where
  m : K
  p : K
  q : K

def PairScale.gauge (s : PairScale K) (a b : K) : Gauge K := ⟨s.m,s.p,s.q,a,b⟩

def triple (v : Valuation K Γ) (m q a f s : K) :=
  max (v a) (max (v (m*f)) (v (q*m^2*s)))

structure Setup (v : Valuation K Γ) (x : ℕ → K) (s : PairScale K) (k : Reserve Γ) : Prop where
  m : v s.m=k.m
  p : v s.p≤1
  q : v s.q≤1
  pn : s.p≠0
  qn : s.q≠0
  ht : x 6=1/(s.p*s.q*s.m^2)
  hc : x 8=1/(s.p^2*s.q*s.m^3)
  u : triple v s.m s.q (x 1) (x 3) (x 9)=k.u
  r : triple v s.m s.q (x 2) (x 4) (x 10)=k.v
  d : max (v (x 13)) (v (s.m*x 42))=k.d
  n : v (x 13)=k.r^5*k.w
  Q : v (forceQ x)=k.r^6
  Z : v (-(x 11)^3/512)=k.r^6
  L : v (-(x 12)/8)=k.W

variable {s : PairScale K} {a b : K}

namespace Setup
variable (h : Setup v x s k)
include h

theorem mn : s.m≠0 := v.pos_iff.mp (h.m.symm ▸ k.m0)

theorem valid (na : a≠0) (nb : b≠0) : (s.gauge a b).Valid x :=
  ⟨h.mn,h.pn,h.qn,na,nb,h.ht,h.hc⟩

theorem sizes :
    let z := point (s.gauge a b) x
    v z.n=k.r^5*k.w/(v a*v b) ∧
    v z.P=k.m*v b^2/v a ∧
    v z.Q=k.m*k.r^6/v a ∧
    v z.Z=k.m*k.r^6/v a ∧
    v z.L=k.m*k.W*v a^2/v b := by
  change v (x 13/(a*b))=_ ∧ v (s.m*b^2/a)=_ ∧ v (s.m*forceQ x/a)=_ ∧
    v (s.m*(-x 11^3/512)/a)=_ ∧ v (s.m*a^2*(-x 12/8)/b)=_
  rw [map_div₀,map_mul,h.n,map_div₀,map_mul,map_pow,h.m,
    map_div₀,map_mul,h.m,h.Q,map_div₀,map_mul,h.m,h.Z,
    map_div₀,map_mul,map_mul,h.m,map_pow,h.L,mul_right_comm k.m (v a^2)]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem frame (p : k.Pair (v a) (v b)) :
    ∃ F : Frame Γ, F.r=k.r ∧ F.w=k.w ∧ F.m=k.m ∧ F.a=v a ∧ F.b=v b ∧
      F.p=v s.p ∧ F.q=v s.q ∧ Cone F := by
  let f : Frame Γ :=
    ⟨k.r,k.w,k.m,v a,v b,v s.p,v s.q,k.r0,k.w0,k.m0,p.a0,p.b0,
      v.pos_iff.mpr h.pn,v.pos_iff.mpr h.qn,k.r1,k.w1,k.m1,p.a1,p.b1,h.p,h.q⟩
  refine ⟨f,rfl,rfl,rfl,rfl,rfl,rfl,rfl,k.lower.trans p.mixed,p.base,p.pair,?_⟩
  change k.m*k.r^3*k.w*v a^2≤v b
  rw [mul_assoc k.m]
  exact p.swap

#print axioms mn
#print axioms valid
#print axioms sizes
#print axioms frame
end Setup
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! Bound the normalized point and specialize all eight low identities in the residue field. These equalities do not require the high coordinates to be integral. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge IsLocalRing Semilinear StagesB MF25.BGenericSquare
open Tail Residual Residual.Paired
open Jet (Integral reduce integralPoint)
variable {K : Type} [Field K] {A : ValuationSubring K} {x : ℕ → K}
    {s : PairScale K} {a b : K} {k : Reserve A.ValueGroup}

def shadow (A : ValuationSubring K) (s : PairScale K) (x : ℕ → K) (a b : K) :=
  reduce A (clip (point (s.gauge a b) x))

theorem three {u f z : K} (p : 0<A.valuation a)
    (h : triple A.valuation s.m s.q u f z≤A.valuation a) :
    A.valuation (u/a)≤1 ∧ A.valuation (s.m*f/a)≤1 ∧ A.valuation (s.q*s.m^2*z/a)≤1 := by
  simp only [map_div₀,div_le_one₀ p]
  simpa only [triple,max_le_iff] using h

namespace Setup
variable (h : Setup A.valuation x s k) (p : k.Pair (A.valuation a) (A.valuation b))
include h p

theorem integral : Integral A (clip (point (s.gauge a b) x)) := by
  let v := A.valuation
  have z : v 0≤1 := by rw [map_zero];exact zero_le
  obtain ⟨ia,iF,iS⟩ := three (s:=s) (u:=x 1) (f:=x 3) (z:=x 9) p.a0 (h.u.trans_le p.au)
  obtain ⟨ib,ig,ir⟩ := three (s:=s) (u:=x 2) (f:=x 4) (z:=x 10) p.b0 (h.r.trans_le p.bv)
  obtain ⟨n,P,Q,Z,L⟩ := h.sizes (a:=a) (b:=b)
  have pos := mul_pos p.a0 p.b0
  have u : v (s.m*x 42/(a*b))≤1 := by
    rw [map_div₀,map_mul _ a b,div_le_one₀ pos]
    exact (le_max_right _ _).trans (h.d.trans_le p.mixed)
  exact ⟨z,h.p,h.q,u,z,ia,iF,iS,ib,ig,ir,
    n.trans_le ((div_le_one₀ pos).mpr (k.lower.trans p.mixed)),
    P.trans_le ((div_le_one₀ p.a0).mpr p.pair),
    Q.trans_le ((div_le_one₀ p.a0).mpr p.base),
    L.trans_le ((div_le_one₀ p.b0).mpr p.swap),
    Z.trans_le ((div_le_one₀ p.a0).mpr p.base)⟩

omit h p in
theorem clip_independent (w : Point K) (i : Fin 14) (hi : Primary.lowOrder i) :
    Primary.eval (clip w) i.val=Primary.eval w i.val := by
  fin_cases i <;> first | rfl | norm_num [Primary.lowOrder] at hi

omit h p in
theorem transfer (g : Integral A (clip (point (s.gauge a b) x)))
    (r : Primary.Applied A.valuation x (s.gauge a b)) :
    Primary.Low (shadow A s x a b) := by
  intro i hi
  let w := point (s.gauge a b) x
  have e : residue A (Primary.eval (integralPoint (clip w) g) i.val)=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    change A.valuation (A.subtype _)<1
    rw [Primary.eval_map _ _ i,Jet.up,clip_independent w i hi]
    exact r.lower i hi
  rw [Primary.eval_map _ _ i,Jet.down] at e
  exact e

#print axioms integral
#print axioms transfer
end Setup

variable [CharZero K] [Algebra PencilField K] {y : K[X]} {w : RowInput K} {ρ l : K}

structure Profile (A : ValuationSubring K) (y : K[X]) (w : RowInput K)
    (ρ l : K) (s : PairScale K) (k : Reserve A.ValueGroup) : Prop where
  view : Setup A.valuation (raw y w) s k
  model : Model A.valuation y w
  hd : w.d=1
  t : Force.Powers A y ρ
  odd : A.valuation (y.coeff 29)=A.valuation ρ^3*A.valuation l
  r : A.valuation ρ=k.r
  wgt : A.valuation l=k.w

theorem Profile.control (h : Profile A y w ρ l s k) (hc : CenteredAtZero A.valuation)
    (p : k.Pair (A.valuation a) (A.valuation b)) :
    Primary.Applied A.valuation (raw y w) (s.gauge a b) ∧
      Primary.Low (shadow A s (raw y w) a b) := by
  obtain ⟨F,r,o,m,u,v,f,g,t⟩ := h.view.frame p
  have z : FirstCost A.valuation (s.gauge a b) F ρ l :=
    ⟨h.view.m.trans m.symm,u.symm,v.symm,f.symm,g.symm,h.r.trans r.symm,h.wgt.trans o.symm,t⟩
  have e := h.view.integral p
  have j := h.view.valid (A.valuation.pos_iff.mp p.a0) (A.valuation.pos_iff.mp p.b0)
  have k0 := apply_primary hc h.model h.hd z j h.t h.odd e
  exact ⟨k0,Setup.transfer e k0⟩

#print axioms Profile.control
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
