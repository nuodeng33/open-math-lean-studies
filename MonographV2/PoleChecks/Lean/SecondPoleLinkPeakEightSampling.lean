import FirstPeakOcticSampling
import SecondPoleLinkMiddleRange
import SecondPoleLinkPeakExtraOcticNarrow
import SecondPoleLinkPeakExtraOcticSlopes

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open Polynomial
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000
variable {R E K Γ : Type} [CommRing R] [CommRing E] [Field K]
    [LinearOrderedCommGroupWithZero Γ]

/-- The actual lower equations involve t and c and one common
multiplier on (s,r). These are the twelve possible monomials.
The last four occur only for the cubic equations. -/
structure Slice (R : Type) where
  one : R
  t : R
  tt : R
  c : R
  s : R
  ss : R
  st : R
  cs : R
  ttt : R
  ct : R
  tts : R
  tss : R

namespace Slice

def map (u : R→+*E) (z : Slice R) : Slice E :=
  ⟨u z.one,u z.t,u z.tt,u z.c,u z.s,u z.ss,u z.st,u z.cs,u z.ttt,u z.ct,u z.tts,u z.tss⟩

def eval (z : Slice R) (k : Bool) (t c s : R) :=
  z.one+z.t*t+z.tt*t^2+z.c*c+z.s*s+z.ss*s^2+z.st*(s*t)+z.cs*(c*s)+
  if k then z.ttt*t^3+z.ct*(c*t)+z.tts*(t^2*s)+z.tss*(t*s^2) else 0

def edge (z : Slice R) (p q e : R) :=
  z.one*(e*p^2*q^2)+z.t*(e*p*q)+z.tt*e+z.c*q+z.s*(e*p^2*q)+z.ss*(e*p^2)+z.st*(e*p)+z.cs

def atPole (z : Slice R) (k : Bool) (p q e : R) :=
  if k then p*q*z.edge p q e+z.ttt*e+z.ct*q+z.tts*(e*p)+z.tss*(e*p^2)
  else z.edge p q e

theorem map_eval (u : R→+*E) (z : Slice R) (k : Bool) (t c s : R) :
    u (z.eval k t c s)=(map u z).eval k (u t) (u c) (u s) := by
  cases k <;> simp [map,eval]

theorem map_pole (u : R→+*E) (z : Slice R) (k : Bool) (p q e : R) :
    u (z.atPole k p q e)=(map u z).atPole k (u p) (u q) (u e) := by
  cases k <;> simp [map,atPole,edge]

theorem transform (z : Slice K) (k : Bool) {p q e : K} (hp : p≠0) (hq : q≠0) (he : e≠0) :
    z.atPole k p q e=e*(p*q)^(if k then 3 else 2 : ℕ)*
      z.eval k (p*q)⁻¹ (e*p^2*q)⁻¹ q⁻¹ := by
  cases k <;> simp [atPole,edge,eval] <;> field_simp
  ring

variable (v : Valuation K Γ)
    (un : ∀ n : ℕ, n≠0 → v (n:K)=1)

include un in
theorem sample {F : K→K} (f : K[X]) (eq : ∀ x, f.eval x=F x)
    (lim : ∀ x, v x=1 → v (F x)<1)
    (z : K) (hz : v z≤1) : v (F z)<1 := by
  rw [←eq]
  refine MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.sampling v un z hz f ?_
  intro n b
  rw [eq]
  exact lim _ (un n b)

theorem eval_atPole (f : Slice K) (k : Bool) (p q e : K[X]) (x : K) :
    ((f.map C).atPole k p q e).eval x=f.atPole k (p.eval x) (q.eval x) (e.eval x) := by
  have h := map_pole (evalRingHom x) (f.map C) k p q e
  have a : (f.map C).map (evalRingHom x)=f := by simp [map]
  rw [a] at h
  exact h

#print axioms eval_atPole

include un in
/-- Regularity in three parameters makes the bounds on unit samples
sufficient, including when both p and q have nonzero residue. -/
theorem extend (f g : Slice K) (w : K) (k : Bool)
    (b : ∀ t c s, v t=1 → v c=1 → v s=1 → v (w*f.eval k t c s-g.eval k t c s)<1)
    (p q e : K) (hp : v p≤1) (hq : v q≤1) (he : v e≤1) :
    v (w*f.atPole k p q e-g.atPole k p q e)<1 := by
  let F := f.map C
  let G := g.map C
  refine sample v un (F:=fun x=>w*f.atPole k x q e-g.atPole k x q e)
    (C w * F.atPole k X (C q) (C e)-G.atPole k X (C q) (C e)) ?_ ?_ p hp
  · intro x
    simp only [F,G,eval_sub,eval_mul,eval_C,eval_X,eval_atPole]
  intro x hx
  refine sample v un (F:=fun y=>w*f.atPole k x y e-g.atPole k x y e)
    (C w * F.atPole k (C x) X (C e)-G.atPole k (C x) X (C e)) ?_ ?_ q hq
  · intro y
    simp only [F,G,eval_sub,eval_mul,eval_C,eval_X,eval_atPole]
  intro y hy
  refine sample v un (F:=fun z=>w*f.atPole k x y z-g.atPole k x y z)
    (C w * F.atPole k (C x) (C y) X-G.atPole k (C x) (C y) X) ?_ ?_ e he
  · intro z
    simp only [F,G,eval_sub,eval_mul,eval_C,eval_X,eval_atPole]
  intro z hz
  have nz (a : K) (ha : v a=1) : a≠0 := v.pos_iff.mp (by rw [ha];exact zero_lt_one)
  rw [transform _ _ (nz x hx) (nz y hy) (nz z hz),transform _ _ (nz x hx) (nz y hy) (nz z hz),
    mul_left_comm w,←mul_sub,map_mul,map_mul,map_pow,map_mul,hz,hx,hy]
  simp only [one_mul,one_pow]
  apply b
  · rw [map_inv₀,map_mul,hx,hy,one_mul,inv_one]
  · rw [map_inv₀,map_mul,map_mul,map_pow,hx,hy,hz,one_pow,one_mul,one_mul,inv_one]
  rw [map_inv₀,hy,inv_one]

#print axioms map
#print axioms eval
#print axioms edge
#print axioms atPole
#print axioms map_eval
#print axioms map_pole
#print axioms transform
#print axioms sample
#print axioms extend

end Slice
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open Polynomial
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000
variable {R E K Γ : Type} [CommRing R] [CommRing E] [Field K]
    [LinearOrderedCommGroupWithZero Γ]

namespace Slice
variable [IsLocalRing R] (v : Valuation K Γ)
    (i : R→+*K) (hi : Function.Injective i) (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)
    (un : ∀ n : ℕ, n≠0 → v (n:K)=1)
local notation "ρ" => IsLocalRing.residue R

include hi hv un in
theorem specialize (f : Slice K) (g : Slice R) (w : K) (k : Bool)
    (p q e : R) (hp : i p≠0) (hq : i q≠0) (he : i e≠0)
    (b : ∀ t c s, v t=1 → v c=1 → v s=1 → v (w*f.eval k t c s-(g.map i).eval k t c s)<1)
    (z : f.eval k (i p*i q)⁻¹ (i e*i p^2*i q)⁻¹ (i q)⁻¹=0) :
    (g.map ρ).atPole k (ρ p) (ρ q) (ρ e)=0 := by
  have le (a : R) : v (i a)≤1 := (hv _).mp ⟨a,rfl⟩
  have m := extend v un f (g.map i) w k b _ _ _ (le p) (le q) (le e)
  rw [transform f k hp hq he,z,mul_zero,mul_zero,zero_sub,v.map_neg] at m
  rw [←map_pole]
  exact strict_zero v i hi hv _ (by rw [map_pole];exact m)

#print axioms specialize
end Slice
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open Polynomial
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000
variable {R E K Γ : Type} [CommRing R] [CommRing E] [Field K]
    [LinearOrderedCommGroupWithZero Γ]
open Final

def poleSlice4 (V W P O : ℕ→K) (t c s r : K) : Slice K :=
  ⟨O 11,
   -t*(P 7-P 11*V 4),
   0,
   -c*P 11,
   s*P 11*W 2,
   2*s*r,
   0,
   0,
   0,
   0,
   0,
   0⟩

theorem poleSlice4_eval (V W P O : ℕ→K) (t c s r : K)
    (a b h : K) : (poleSlice4 V W P O t c s r).eval false a b h=
      raw4 V W P O (a*t) (b*c) (h*s) (h*r) := by
  simp only [poleSlice4,Slice.eval,raw4,Bool.false_eq_true,ite_false]
  ring

#print axioms poleSlice4
#print axioms poleSlice4_eval

def poleSlice5 (V W P L O : ℕ→K) (t c s : K) : Slice K :=
  ⟨O 10,
   -t*Upper.c0 V P,
   -t^2*L 6,
   0,
   -s*P 8,
   -W 2*s^2,
   0,
   2*c*s,
   0,
   0,
   0,
   0⟩

theorem poleSlice5_eval (V W P L O : ℕ→K) (t c s : K)
    (a b h : K) : (poleSlice5 V W P L O t c s).eval false a b h=
      raw5 V W P L O (a*t) (b*c) (h*s) := by
  simp only [poleSlice5,Slice.eval,raw5,Bool.false_eq_true,ite_false]
  ring

#print axioms poleSlice5
#print axioms poleSlice5_eval

def poleSlice6 (T V W P L O : ℕ→K) (t c s r : K) : Slice K :=
  ⟨O 9,
   t*(V 5*P 8-P 5-W 2*P 7+P 11*(T 6-W 0*V 6)),
   -t^2*L 5,
   -c*V 6*P 11,
   -s*(P 7-P 11*T 8)-r*P 8,
   -W 1*s^2+2*V 6*s*r,
   0,
   2*c*r,
   0,
   0,
   0,
   0⟩

theorem poleSlice6_eval (T V W P L O : ℕ→K) (t c s r : K)
    (a b h : K) : (poleSlice6 T V W P L O t c s r).eval false a b h=
      raw6 T V W P L O (a*t) (b*c) (h*s) (h*r) := by
  simp only [poleSlice6,Slice.eval,raw6,Bool.false_eq_true,ite_false]
  ring

#print axioms poleSlice6
#print axioms poleSlice6_eval

def poleSlice7 (Y T V W P L O : ℕ→K) (t c s r : K) : Slice K :=
  ⟨O 7-Y 29*(O 10)/4-Y 30*(O 9)/4,
   t*(-P 3-W 2*P 5-W 1*P 6-W 0*P 7+T 7*P 8)-Y 29*(-t*Upper.c0 V P)/4-Y 30*(t*(V 5*P 8-P 5-W 2*P 7+P 11*(T 6-W 0*V 6)))/4,
   t^2*(-L 3-W 1*L 6-W 2*L 5+P 11)-Y 29*(-t^2*L 6)/4-Y 30*(-t^2*L 5)/4,
   -c*P 7-Y 30*(-c*V 6*P 11)/4,
   s*(-P 5+P 11*T 6)-r*P 6-Y 29*(-s*P 8)/4-Y 30*(-s*(P 7-P 11*T 8)-r*P 8)/4,
   s^2*(V 3-T 7)+2*s*r*V 4-Y 29*(-W 2*s^2)/4-Y 30*(-W 1*s^2+2*V 6*s*r)/4,
   -2*t*(s*L 5+r*L 6),
   2*c*(s*V 5+r*V 6)-Y 29*(2*c*s)/4-Y 30*(2*c*r)/4,
   0,
   0,
   0,
   0⟩

theorem poleSlice7_eval [CharZero K] (Y T V W P L O : ℕ→K) (t c s r : K)
    (a b h : K) : (poleSlice7 Y T V W P L O t c s r).eval false a b h=
      raw7 Y T V W P L O (a*t) (b*c) (h*s) (h*r) := by
  simp only [poleSlice7,Slice.eval,raw7,base7,raw5,raw6,Bool.false_eq_true,ite_false]
  ring

#print axioms poleSlice7
#print axioms poleSlice7_eval

def poleSlice8 (T V W P L O : ℕ→K) (t c s : K) : Slice K :=
  ⟨termO6 V O,
   t*termT6 T V W P,
   t^2*termD6 V W L,
   c*termC6 V P,
   s*termU6 V P,
   s^2*termG6 V W L,
   s*t*termS6 V L,
   2*c*s*termM6 V,
   t^3*termB6 V W,
   -2*c*t*termL6 L,
   -3*t^2*s,
   0⟩

theorem poleSlice8_eval (T V W P L O : ℕ→K) (t c s : K)
    (a b h : K) : (poleSlice8 T V W P L O t c s).eval true a b h=
      row6 T V W P L O (a*t) (b*c) (h*s) := by
  simp only [poleSlice8,Slice.eval,row6,ite_true]
  ring

#print axioms poleSlice8
#print axioms poleSlice8_eval

def poleSlice9 (T V W P L O : ℕ→K) (t c s r : K) : Slice K :=
  ⟨termO5 V O,
   t*termT5 T V W P,
   t^2*termD5 V W P L,
   c*termC5 V P,
   s*termU5 V P+r*termV5 P,
   s^2*termG5 V W L+2*s*r*termZ5 V,
   s*t*termS5 V P L+r*t*termR5 L,
   2*c*s*termM5 V+2*c*r*termN5 V,
   t^3*termB5 V W,
   -2*c*t*termL5 L,
   -3*t^2*r,
   0⟩

theorem poleSlice9_eval (T V W P L O : ℕ→K) (t c s r : K)
    (a b h : K) : (poleSlice9 T V W P L O t c s r).eval true a b h=
      row5 T V W P L O (a*t) (b*c) (h*s) (h*r) := by
  simp only [poleSlice9,Slice.eval,row5,ite_true]
  ring

#print axioms poleSlice9
#print axioms poleSlice9_eval

def poleSlice10 (T V W P L O : ℕ→K) (t c s r : K) : Slice K :=
  ⟨termO3 V W O,
   t*termT3 T V W P,
   t^2*termD3 V W P L,
   c*termC3 V W P,
   s*termU3 T V W P+r*termV3 V W P,
   s^2*termG3 V W P L+2*s*r*termZ3 V W,
   s*t*termS3 V W P L+r*t*termR3 V W L,
   2*c*s*termM3 V W+2*c*r*termN3 V W,
   t^3*termB3 V W,
   -2*c*t*termL3 V W L+c*t*P 11,
   -3*t^2*((W 1-(3*V 5+2*W 1)/8)*s+(W 2-(3*V 6+2*W 2)/8)*r),
   -4*t*s*r⟩

theorem poleSlice10_eval [CharZero K] (T V W P L O : ℕ→K) (t c s r : K)
    (a b h : K) : (poleSlice10 T V W P L O t c s r).eval true a b h=
      row3 T V W P L O (a*t) (b*c) (h*s) (h*r) := by
  simp only [poleSlice10,Slice.eval,row3,ite_true]
  ring

#print axioms poleSlice10
#print axioms poleSlice10_eval

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
