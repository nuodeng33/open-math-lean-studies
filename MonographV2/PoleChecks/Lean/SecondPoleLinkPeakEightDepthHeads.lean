import SecondPoleLinkPeakEightObserved
import SecondPoleLinkPeakExtraDepthRows
import SecondPoleLinkPeakUpperSecond
import SecondPoleLinkPeakEightSystem
import SecondPoleLinkDeepCut

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open DeepOctic
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
variable {R K Γ : Type} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ}

namespace Slice

def constant (z : Slice R) := z.one+z.s+z.ss
def linear (z : Slice R) := z.t+z.st
def contact (z : Slice R) := z.c+z.cs
def lower (z : Slice R) (h : R) := h*z.constant+z.linear
def upper (z : Slice R) (h : R) := h*(z.lower h*h+z.tt)+z.ttt+z.tts*h+z.tss*h^2

theorem upper_eq (z : Slice R) (h : R) :
    z.upper h=z.atPole true h 1 1-z.atPole true h 1 0 := by
  simp [upper,lower,constant,linear,atPole,edge]
  ring

theorem c_eq (z : Slice R) (k : Bool) :
    z.contact=z.eval k 0 1 1-z.eval k 0 0 1 := by
  cases k <;> simp [contact,eval] <;> ring

theorem read_low {z : Slice K} {h e : K} (hn : h≠0) (en : e≠0)
    (a : z.eval false h⁻¹ (e*h^2)⁻¹ 1=0) :
    e*(h*z.lower h+z.tt)+z.contact=0 := by
  have t := transform z false hn one_ne_zero en
  simp only [mul_one,inv_one,a,mul_zero] at t
  rw [atPole,ite_eq_right (by decide),edge] at t
  unfold lower constant linear contact
  linear_combination t

theorem read_high {z : Slice K} {h e : K} (hn : h≠0) (en : e≠0)
    (a : z.eval true h⁻¹ (e*h^2)⁻¹ 1=0) :
    e*z.upper h+h*z.contact+z.ct=0 := by
  have t := transform z true hn one_ne_zero en
  simp only [mul_one,inv_one,a,mul_zero] at t
  rw [atPole,ite_eq_left rfl,edge] at t
  unfold upper lower constant linear contact
  linear_combination t

/-- On the deep chart only the value at the actual pair of
displacements is needed, so the multiplier on the pair is one. -/
structure Fit (v : Valuation K Γ) (k : Bool) (f g : Slice K) (m : K) : Prop where
  close : ∀ t c, v t≤1 → v c≤1 → v (m*f.eval k t c 1-g.eval k t c 1)<1
  model : ∀ t c, v t≤1 → v c≤1 → v (g.eval k t c 1)≤1

variable {k : Bool} {m : K} {f g : Slice K}

theorem Fit.c (w : Fit v k f g m) : v (m*f.contact-g.contact)<1 := by
  have a := w.close 0 1 (by rw [map_zero];exact zero_le) (map_one v).le
  have b := w.close 0 0 (by rw [map_zero];exact zero_le) (by rw [map_zero];exact zero_le)
  rw [show m*f.contact-g.contact=(m*f.eval k 0 1 1-g.eval k 0 1 1)-
    (m*f.eval k 0 0 1-g.eval k 0 0 1) by rw [c_eq f k,c_eq g k];ring]
  exact v.map_sub_lt a b

theorem Fit.size (w : Fit v k f g m) {t c : K} (ht : v t≤1) (hc : v c≤1) :
    v (m*f.eval k t c 1)≤1 := (Near.of_gap (w.model _ _ ht hc) (w.close _ _ ht hc)).le

theorem Fit.base (w : Fit v false f g m) : v (m*f.constant)≤1 := by
  have z : v 0≤1 := by rw [map_zero];exact zero_le
  simpa [constant,eval] using w.size z z

theorem Fit.line (w : Fit v false f g m) (n : v 2=1) :
    v (m*f.linear)≤1 := by
  have z : v 0≤1 := by rw [map_zero];exact zero_le
  have a := w.size (map_one v).le z
  have b := w.size (show v (-1)≤1 by rw [v.map_neg,map_one]) z
  have e : m*f.eval false 1 0 1-m*f.eval false (-1) 0 1=2*(m*f.linear) := by
    simp [linear,eval]
    ring
  have r := v.map_sub_le a b
  rwa [e,map_mul,n,one_mul] at r

theorem Fit.lower_bound (w : Fit v false f g m) (n : v 2=1)
    {h : K} (le : v h≤1) : v (m*f.lower h)≤1 := by
  rw [lower,mul_add,mul_left_comm m h]
  apply v.map_add_le _ (w.line n)
  rw [map_mul]
  exact (mul_le_of_le_one_left zero_le le).trans w.base

#print axioms constant
#print axioms linear
#print axioms contact
#print axioms lower
#print axioms upper
#print axioms upper_eq
#print axioms c_eq
#print axioms read_low
#print axioms read_high
#print axioms Fit
#print axioms Fit.c
#print axioms Fit.size
#print axioms Fit.base
#print axioms Fit.line
#print axioms Fit.lower_bound
end Slice
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open DeepOctic
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
variable {R K Γ : Type} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ}
open Polynomial

namespace Slice
variable {f g : Slice K} {m : K}

theorem reciprocal_eval (f : Slice K) {x : K} (n : x≠0) :
    f.upper x=x^3*f.eval true x⁻¹ 0 1 := by
  simp [eval,upper,lower,constant,linear]
  field_simp
  ring

theorem Fit.top (w : Fit v true f g m)
    (un : ∀ n : ℕ, n≠0 → v (n:K)=1) {p : K} (hp : v p≤1) :
    v (m*f.upper p-g.upper p)<1 := by
  refine sample v un (F:=fun x=>m*f.upper x-g.upper x)
    (C m * (f.map C).upper X-(g.map C).upper X) ?_ ?_ p hp
  · intro x
    simp [map,upper,lower,constant,linear]
  intro x hx
  have n : x≠0 := v.pos_iff.mp (by rw [hx];exact zero_lt_one)
  rw [reciprocal_eval _ n,reciprocal_eval _ n,mul_left_comm m,←mul_sub,map_mul,map_pow,hx,one_pow,one_mul]
  exact w.close _ _ (by rw [map_inv₀,hx,inv_one]) (by rw [map_zero];exact zero_le)

theorem map_upper {E : Type} [CommRing E] (u : R→+*E) (g : Slice R) (p : R) :
    (g.map u).upper (u p)=u (g.upper p) := by
  simp [map,upper,lower,constant,linear]

theorem map_contact {E : Type} [CommRing E] (u : R→+*E) (g : Slice R) :
    (g.map u).contact=u g.contact := by simp [map,contact]

variable [IsLocalRing R] (i : R→+*K) (hi : Function.Injective i)
    (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R

include hi hv in
theorem lift_gap {x : K} {a : R} (b : R) (h : v (x-i a)<1) (k : ρ a=ρ b) :
    v (x-i b)<1 := by
  have le : v (i (a-b))≤1 := (hv _).mp ⟨_,rfl⟩
  have lt : v (i (a-b))<1 := lt_of_le_of_ne le (by
    intro e
    apply (residue_unit v i hi hv (a-b)).mpr e
    rw [map_sub,k,sub_self])
  rw [map_sub] at lt
  have j := v.map_add_lt h lt
  rwa [sub_add_sub_cancel] at j

include hi hv in
theorem Fit.upper_limit {a : Slice R} (w : Fit v true f (a.map i) m)
    (un : ∀ n : ℕ, n≠0 → v (n:K)=1) (p b : R) (hz : ρ p=0)
    (k : (a.map ρ).ttt=ρ b) : v (m*f.upper (i p)-i b)<1 := by
  have t := w.top un (show v (i p)≤1 from (hv _).mp ⟨_,rfl⟩)
  rw [map_upper] at t
  apply lift_gap i hi hv b t
  rw [←map_upper,hz]
  simpa [upper] using k

include hi hv in
theorem Fit.contact_limit {a : Slice R} {k : Bool} (w : Fit v k f (a.map i) m)
    (b : R) (e : (a.map ρ).contact=ρ b) : v (m*f.contact-i b)<1 := by
  have j := w.c
  rw [map_contact] at j
  apply lift_gap i hi hv b j
  rwa [←map_contact]

#print axioms reciprocal_eval
#print axioms Fit.top
#print axioms map_upper
#print axioms map_contact
#print axioms lift_gap
#print axioms Fit.upper_limit
#print axioms Fit.contact_limit
end Slice
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
open Sector
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
variable {K : Type} [Field K]

structure Input (K : Type) where
  z : Upper.Raw K
  Y : ℕ→K
  T : ℕ→K
  V : ℕ→K
  W : ℕ→K
  P : ℕ→K
  L : ℕ→K
  O : ℕ→K
  Z : ℕ→K
  H : K
  j : K
  k : K
  x : K
  u : K
  s : K
  r : K
  μ : K
  h : K
  δ : K

namespace Input
variable (d : Input K)
def tc := (d.μ^2)⁻¹
def cc := (d.μ^3)⁻¹

def f4 := poleSlice4 d.V d.W d.P d.O d.tc d.cc d.s d.r
def f5 := poleSlice5 d.V d.W d.P d.L d.O d.tc d.cc d.s
def f6 := poleSlice6 d.T d.V d.W d.P d.L d.O d.tc d.cc d.s d.r
def f7 := poleSlice7 d.Y d.T d.V d.W d.P d.L d.O d.tc d.cc d.s d.r
def f8 := poleSlice8 d.T d.V d.W d.P d.L d.O d.tc d.cc d.s
def f9 := poleSlice9 d.T d.V d.W d.P d.L d.O d.tc d.cc d.s d.r
def f10 := poleSlice10 d.T d.V d.W d.P d.L d.O d.tc d.cc d.s d.r

def m0 := 8*d.Z 0-d.Y 30*Upper.d0 d.V d.P-d.Y 29*Upper.c0 d.V d.P
def m1 := 8*d.Z 1-d.Y 30*Upper.d1 d.V d.W d.P d.L-d.Y 29*Upper.c1 d.V d.W d.L
def m2 := 8*d.Z 2-d.Y 30*Upper.d2 d.V d.W d.L-d.Y 29*Upper.c2 d.V d.W d.L

def chart : Chart K where
  x := d.μ*d.x
  u := d.μ^2*d.u
  h := d.h
  δ := d.δ
  F := d.μ*d.z.f/d.z.a
  G := d.μ*d.z.g/d.z.b
  S := d.μ^2*d.s/d.z.a
  Z := d.μ^2*d.r/d.z.b
  H := d.H/(d.z.a*d.z.b)
  D₀ := d.μ^2*d.k/(d.z.a*d.z.b)
  D₁ := d.μ*d.j/(d.z.a*d.z.b)
  k4 := d.μ^4*d.f4.constant/(d.z.a*d.z.b)
  k5 := d.μ^5*d.f5.lower d.h/d.z.a
  k6 := d.μ^5*d.f6.lower d.h/d.z.b
  k7 := d.μ^5*d.f7.lower d.h/(d.z.a*d.z.b)
  k8 := d.μ^6*d.f8.upper d.h/d.z.a
  k9 := d.μ^6*d.f9.upper d.h/d.z.b
  k10 := d.μ^6*d.f10.upper d.h/(d.z.a*d.z.b)
  y6 := -(d.μ*d.z.a*d.V 6)/3
  y7 := d.μ*(d.Y 30*d.V 6/4-d.V 4)/3
  c8 := d.μ^6*d.f8.contact/d.z.a
  c9 := d.μ^6*d.f9.contact/d.z.b
  c10 := d.μ^6*d.f10.contact/(d.z.a*d.z.b)
  a0 := d.μ^3*Upper.c0 d.V d.P/d.z.a
  a1 := d.μ^2*(Upper.c1 d.V d.W d.L-d.s)/d.z.a
  a2 := d.μ*Upper.c2 d.V d.W d.L/d.z.a
  a3 := -8
  b0 := d.μ^3*d.m0/(8*d.z.a*d.z.b)
  b1 := d.μ^2*(d.m1+40*(d.z.a*d.r+d.z.b*d.s))/(8*d.z.a*d.z.b)
  b2 := d.μ*d.m2/(8*d.z.a*d.z.b)
  b3 := 80-d.H/(3*d.z.a*d.z.b)

#print axioms tc
#print axioms cc
#print axioms f4
#print axioms f5
#print axioms f6
#print axioms f7
#print axioms f8
#print axioms f9
#print axioms f10
#print axioms m0
#print axioms m1
#print axioms m2
#print axioms chart
end Input
#print axioms Input
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
open Sector
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
variable {K : Type} [Field K]

structure Source (d : Input K) : Prop where
  na : d.z.a≠0
  nb : d.z.b≠0
  nm : d.μ≠0
  nh : d.h≠0
  nd : d.δ≠0
  data : Upper.Source d.z d.Y d.T d.V d.W d.P d.L
  eta : d.x*d.H=3*d.z.e
  k : d.P 7-d.P 11*d.V 4=d.k
  j : 2*d.L 3+d.P 11-2*d.W 1*d.L 6-2*d.W 2*d.L 5=2*d.j
  top : d.H*d.x^2=6*d.k+6*d.x*d.j
  pair : Upper.Equations d.z d.V d.W d.P d.L d.x d.u d.s d.r
  third : 3*d.m0+3*d.m1*d.x+3*d.m2*d.x^2+(1920*d.z.a*d.z.b-8*d.H)*d.x^3+
        (24*d.j+72*(d.z.a*d.z.g+d.z.b*d.z.f)-12*(d.x*d.H))*d.u-
        d.x*(-120*(d.z.a*d.r+d.z.b*d.s))=0
  low : Lower d.Y d.T d.V d.W d.P d.L d.O (d.h⁻¹*d.tc) ((d.δ*d.h^2)⁻¹*d.cc) d.s d.r

variable [CharZero K] {d : Input K}

theorem Source.root (h : Source d) : d.P 11=d.x*d.H/3 := by
  rw [h.data.p9,h.eta]
  ring

theorem Source.seventh (h : Source d) :
    d.f7.tt=d.tc^2*(-d.j-6*(d.z.a*d.z.g+d.z.b*d.z.f)+d.x*d.H/2) ∧
    d.f7.contact=d.cc*(-d.k-4*(d.z.a*d.r+d.z.b*d.s)+
      (d.Y 30*d.V 6/4-d.V 4)*(d.x*d.H/3)) := by
  have s := h.data
  constructor
  · have j := h.j
    rw [s.solveW2,s.solveW3,s.l6,s.l7,h.root] at j
    simp only [Input.f7,poleSlice7,s.l6,s.l7,s.tag2,s.tag3,s.solveW2,s.solveW3,h.root]
    linear_combination -d.tc^2*j/2
  simp only [Slice.contact,Input.f7,poleSlice7,s.solveV2,s.solveV3,s.tag2,s.tag3]
  rw [←h.k,h.root]
  ring

theorem Source.tenth (h : Source d) :
    d.f10.ct=d.cc*d.tc*(-2*(d.j+3*(d.z.a*d.z.g+d.z.b*d.z.f))+2*(d.x*d.H)/3) := by
  have s := h.data
  have j := h.j
  rw [s.solveW2,s.solveW3,s.l6,s.l7,h.root] at j
  simp only [Input.f10,poleSlice10,Final.termL3,s.l6,s.l7,s.solveW2,s.solveW3,
    s.solveV2,s.solveV3,h.root]
  linear_combination -d.tc*d.cc*j

#print axioms Source
#print axioms Source.root
#print axioms Source.seventh
#print axioms Source.tenth
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
open Sector
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
variable {K : Type} [Field K]

variable [CharZero K] {d : Input K}

theorem Source.rows (h : Source d) : Rows d.chart := by
  have na := h.na
  have nb := h.nb
  have nm := h.nm
  have r4 := Slice.read_low (z:=d.f4) h.nh h.nd (by
    rw [Input.f4,poleSlice4_eval,one_mul,one_mul]
    exact h.low.fourth)
  have r5 := Slice.read_low (z:=d.f5) h.nh h.nd (by
    rw [Input.f5,poleSlice5_eval,one_mul]
    exact h.low.fifth)
  have r6 := Slice.read_low (z:=d.f6) h.nh h.nd (by
    rw [Input.f6,poleSlice6_eval,one_mul,one_mul]
    exact h.low.sixth)
  have r7 := Slice.read_low (z:=d.f7) h.nh h.nd (by
    rw [Input.f7,poleSlice7_eval,one_mul,one_mul]
    exact h.low.seventh)
  have r8 := Slice.read_high (z:=d.f8) h.nh h.nd (by
    rw [Input.f8,poleSlice8_eval,one_mul]
    exact h.low.eighth)
  have r9 := Slice.read_high (z:=d.f9) h.nh h.nd (by
    rw [Input.f9,poleSlice9_eval,one_mul,one_mul]
    exact h.low.ninth)
  have r10 := Slice.read_high (z:=d.f10) h.nh h.nd (by
    rw [Input.f10,poleSlice10_eval,one_mul,one_mul]
    exact h.low.tenth)
  constructor <;> simp only [Chart.M,Chart.J,Chart.e,Input.chart]
  · linear_combination (norm := (field_simp;ring)) (-d.μ^2/(6*d.z.a*d.z.b))*h.top
  · linear_combination (norm := (field_simp;ring)) (d.μ^3/d.z.a)*h.pair.1
  · linear_combination (norm := (field_simp;ring)) (d.μ^3/(24*d.z.a*d.z.b))*h.third
  · rw [Slice.lower,show d.f4.tt=0 from rfl,
      show d.f4.linear= -d.tc*d.k by rw [←h.k];simp [Slice.linear,Input.f4,poleSlice4],
      show d.f4.contact= -d.cc*(d.x*d.H/3) by rw [←h.root];simp [Slice.contact,Input.f4,poleSlice4],
      Input.tc,Input.cc] at r4
    linear_combination (norm := (field_simp;ring)) (d.μ^4/(d.z.a*d.z.b))*r4
  · rw [show d.f5.tt= -d.tc^2*d.z.f by rw [←h.data.l6];rfl,
      show d.f5.contact=2*d.cc*d.s by simp [Slice.contact,Input.f5,poleSlice5],
      Input.tc,Input.cc] at r5
    linear_combination (norm := (field_simp;ring)) (d.μ^5/d.z.a)*r5
  · rw [show d.f6.tt= -d.tc^2*d.z.g by rw [←h.data.l7];rfl,
      show d.f6.contact=d.cc*(2*d.r-d.V 6*(d.x*d.H/3)) by
        rw [←h.root];simp only [Slice.contact,Input.f6,poleSlice6];ring,
      Input.tc,Input.cc] at r6
    linear_combination (norm := (field_simp;ring)) (d.μ^5/d.z.b)*r6
  · rw [h.seventh.1,h.seventh.2,Input.tc,Input.cc] at r7
    linear_combination (norm := (field_simp;ring)) (d.μ^5/(d.z.a*d.z.b))*r7
  · rw [show d.f8.ct= -2*d.cc*d.tc*d.z.f by rw [←h.data.l6];rfl,Input.tc,Input.cc] at r8
    linear_combination (norm := (field_simp;ring)) (d.μ^6/d.z.a)*r8
  · rw [show d.f9.ct= -2*d.cc*d.tc*d.z.g by rw [←h.data.l7];rfl,Input.tc,Input.cc] at r9
    linear_combination (norm := (field_simp;ring)) (d.μ^6/d.z.b)*r9
  rw [h.tenth,Input.tc,Input.cc] at r10
  linear_combination (norm := (field_simp;ring)) (d.μ^6/(d.z.a*d.z.b))*r10

#print axioms Source.rows
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic
open Polynomial OrderedB BRowBridge Window
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
variable {K : Type} [Field K]

theorem intercept_three (P V R : (DualNumber K)[X])
    (p8 : (P.coeff 8).snd=0) (p11 : (P.coeff 11).fst=0) (v5 : (V.coeff 5).fst=0)
    (h : cut V P 3=R.coeff 3+P.coeff 11*(V.coeff 0-V.coeff 5*V.coeff 3)) :
    read P 3-read P 8*read V 3=read R 3+read P 11*read V 0 := by
  have j := congrArg TrivSqZeroExt.snd h
  change (P.coeff 3).snd-((P.coeff 8).fst*(V.coeff 3).snd+(P.coeff 8).snd*(V.coeff 3).fst)=
    (R.coeff 3).snd+((P.coeff 11).fst*(V.coeff 0-V.coeff 5*V.coeff 3).snd+
      (P.coeff 11).snd*((V.coeff 0).fst-(V.coeff 5).fst*(V.coeff 3).fst)) at j
  rw [p8,p11,v5,zero_mul,add_zero,zero_mul,zero_add,sub_zero] at j
  exact j

theorem read_tenJ (W P L : (DualNumber K)[X]) (a : (W.coeff 1).fst=0)
    (b : (W.coeff 2).snd=0) :
    (tenJ W P L).snd=2*read L 3+read P 11-2*read W 1*read L 6-2*read W 2*read L 5 := by
  change 2*(L.coeff 3).snd+0*(L.coeff 3).fst+(P.coeff 11).snd-
    (2*(W.coeff 1).fst*(L.coeff 6).snd+(2*(W.coeff 1).snd+0*(W.coeff 1).fst)*(L.coeff 6).fst)-
    (2*(W.coeff 2).fst*(L.coeff 5).snd+(2*(W.coeff 2).snd+0*(W.coeff 2).fst)*(L.coeff 5).fst)=
    2*(L.coeff 3).snd+(P.coeff 11).snd-2*(W.coeff 1).snd*(L.coeff 6).fst-
      2*(W.coeff 2).fst*(L.coeff 5).snd
  rw [a,b]
  ring

#print axioms intercept_three
#print axioms read_tenJ
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.DeepOctic

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R

open SecondPole.Window SecondWide SecondPole.DeepOctic

def secondDeepSlots :=
  let Y := secondOriginalDualTarget
  let T := sectionT Y secondOriginalDualRow
  let V := vOf Y T
  let Q := Y/ₘT
  let U := wbar V (wOf Y T)
  Sector.slots (read (shiftR0 Q V) 3) (read (shiftR1 Q V U) 3) (read (shiftR2 Q V U) 3)

theorem second_deep_heads :
    2*preL 3+preP 11-2*preW 1*preL 6-2*preW 2*preL 5=2*secondFiniteActualH1.snd ∧
    preP 7-preP 11*preV 4=secondFiniteActualH0.snd ∧
    preP 3-preP 8*preV 3=secondDeepSlots 0+preP 11*preV 0 := by
  let Y := secondOriginalDualTarget
  let w := secondOriginalDualRow
  let T := sectionT Y w
  obtain ⟨hy,hY,hT⟩ := second_upper_grade
  have ht : SectionOK Y w T := sectionT_ok hy _
  obtain ⟨hV,hP,hW,_⟩ := finite_high_graded_div (secondDualGrade (fractionSign P31)) hy ht.cent hY hT
  obtain ⟨j,q,_⟩ := (second_dual_heads (hW 2).1 (hW 1).1 (hV 6).1 (hV 5).1).2.2.2.2.2
  refine ⟨(read_tenJ (wOf Y T) (pOf Y T) (lOf Y T) (hW 1).1 (hW 2).1).symm.trans j,?_,?_⟩
  · have e0 : ((pOf Y T).coeff 11).fst=0 := (hP 11).1
    rw [←q]
    change preP 7-preP 11*preV 4=preP 7-(((pOf Y T).coeff 11).fst*((vOf Y T).coeff 4).snd+preP 11*preV 4)
    rw [e0,zero_mul,zero_add]
  have h9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11 := by
    rw [ht.P9,ht.P11,mul_assoc]
  exact intercept_three (pOf Y T) (vOf Y T) (shiftR0 (Y/ₘT) (vOf Y T))
    (hP 8).1 (hP 11).1 (hV 5).1 (low_cut_intercept hy ht.cent ht.P10 h9 0)

#print axioms secondDeepSlots
#print axioms second_deep_heads

end
end MultiplicationBudget.BReflection.Semilinear
