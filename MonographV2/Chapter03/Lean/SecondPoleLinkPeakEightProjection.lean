import SecondPoleLinkPeakEightSampling

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open Polynomial
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 28000
variable {R E K Γ : Type} [CommRing R] [CommRing E] [Field K]
    [LinearOrderedCommGroupWithZero Γ]

def disturb (w : Point R) (t c s : R) : Point R :=
  {w with t:=t*w.t, c:=c*w.c, s:=s*w.s, r:=s*w.r}

#print axioms disturb

def projected4 (w : Point R) : Slice R :=
  ⟨9*w.L*w.d^2*w.g+540*w.P*w.a^2*w.d^2*w.f+9*w.Q*w.d^2*w.f+360*w.a*w.d^3*w.g
    +360*w.b*w.d^3*w.f-126*w.L*w.b*w.d^3-5400*w.P*w.a^3*w.d^3-w.P*w.f^3
    -126*w.Q*w.a*w.d^3-6480*w.a*w.b*w.d^4-18*w.d^4*w.n-18*w.d^3*w.e-18*w.d^2*w.f*w.g,
   54*w.L*w.b*w.d*w.t+1080*w.P*w.a^3*w.d*w.t+54*w.Q*w.a*w.d*w.t+3240*w.a*w.b*w.d^2*w.t
    +27*w.d^2*w.n*w.t-18*w.f*w.g*w.t,
   0,
   -9*w.c*w.e,
   0,
   54*w.r*w.s,
   0,
   0,
   0,
   0,
   0,
   0⟩

theorem projected4_eval (w : Point R) (t c s : R) :
    (projected4 w).eval false t c s=value4 (disturb w t c s) := by
  simp only [projected4,Slice.eval,value4,disturb,Bool.false_eq_true,ite_false]
  ring

theorem projected4_map (u : R→+*E) (w : Point R) :
    (projected4 w).map u=projected4 (Point.map u w) := by
  simp [projected4,Slice.map,Point.map,map_ofNat]

#print axioms projected4
#print axioms projected4_eval
#print axioms projected4_map

def projected5 (w : Point R) : Slice R :=
  ⟨7*w.d^4*w.f-2*w.L*w.d^4-96*w.a*w.d^5,
   3*w.L*w.d^2*w.t+120*w.a*w.d^3*w.t-6*w.d^2*w.f*w.t,
   -3*w.f*w.t^2,
   0,
   12*w.d^3*w.s,
   0,
   0,
   6*w.c*w.s,
   0,
   0,
   0,
   0⟩

theorem projected5_eval (w : Point R) (t c s : R) :
    (projected5 w).eval false t c s=value5 (disturb w t c s) := by
  simp only [projected5,Slice.eval,value5,disturb,Bool.false_eq_true,ite_false]
  ring

theorem projected5_map (u : R→+*E) (w : Point R) :
    (projected5 w).map u=projected5 (Point.map u w) := by
  simp [projected5,Slice.map,Point.map,map_ofNat]

#print axioms projected5
#print axioms projected5_eval
#print axioms projected5_map

def projected6 (w : Point R) : Slice R :=
  ⟨40*w.P*w.a*w.d^3*w.f+7*w.d^4*w.g-360*w.P*w.a^2*w.d^4-w.P*w.d^2*w.f^2-2*w.Q*w.d^4
    -96*w.b*w.d^5,
   180*w.P*w.a^2*w.d^2*w.t+3*w.Q*w.d^2*w.t+120*w.b*w.d^3*w.t-w.P*w.f^2*w.t-6*w.d^2*w.g*w.t,
   -3*w.g*w.t^2,
   0,
   12*w.d^3*w.r,
   3*w.P*w.s^2,
   0,
   6*w.c*w.r,
   0,
   0,
   0,
   0⟩

theorem projected6_eval (w : Point R) (t c s : R) :
    (projected6 w).eval false t c s=value6 (disturb w t c s) := by
  simp only [projected6,Slice.eval,value6,disturb,Bool.false_eq_true,ite_false]
  ring

theorem projected6_map (u : R→+*E) (w : Point R) :
    (projected6 w).map u=projected6 (Point.map u w) := by
  simp [projected6,Slice.map,Point.map,map_ofNat]

#print axioms projected6
#print axioms projected6_eval
#print axioms projected6_map

def projected7 (w : Point R) : Slice R :=
  ⟨8*w.L*w.d^3*w.g+84*w.P*w.a*w.d^2*w.f^2+8*w.Q*w.d^3*w.f+252*w.a*w.d^4*w.g
    +252*w.b*w.d^4*w.f+6*w.d^5*w.n+3*w.d^4*w.e-126*w.L*w.b*w.d^4-5400*w.P*w.a^3*w.d^4
    -4*w.P*w.d*w.f^3-126*w.Q*w.a*w.d^4-3888*w.a*w.b*w.d^5-16*w.d^3*w.f*w.g,
   12*w.L*w.d*w.g*w.t+720*w.P*w.a^2*w.d*w.f*w.t+12*w.Q*w.d*w.f*w.t+504*w.a*w.d^2*w.g*w.t
    +504*w.b*w.d^2*w.f*w.t+24*w.d^3*w.n*w.t+18*w.d^2*w.e*w.t-1440*w.P*w.a^3*w.d^2*w.t
    -36*w.P*w.a*w.f^2*w.t-72*w.d*w.f*w.g*w.t,
   18*w.L*w.b*w.t^2+360*w.P*w.a^3*w.t^2+18*w.Q*w.a*w.t^2+2160*w.a*w.b*w.d*w.t^2
    +18*w.d*w.n*w.t^2+9*w.e*w.t^2-108*w.a*w.g*w.t^2-108*w.b*w.f*w.t^2,
   36*w.L*w.b*w.c*w.d+720*w.P*w.a^3*w.c*w.d+36*w.Q*w.a*w.c*w.d+2160*w.a*w.b*w.c*w.d^2
    +18*w.c*w.d^2*w.n+12*w.c*w.d*w.e-12*w.c*w.f*w.g,
   18*w.L*w.d^2*w.r+1080*w.P*w.a^2*w.d^2*w.s+18*w.Q*w.d^2*w.s+576*w.a*w.d^3*w.r
    +576*w.b*w.d^3*w.s-6*w.P*w.f^2*w.s-36*w.d^2*w.f*w.r-36*w.d^2*w.g*w.s,
   -36*w.P*w.a*w.s^2-72*w.d*w.r*w.s,
   -36*w.f*w.r*w.t-36*w.g*w.s*w.t,
   -72*w.a*w.c*w.r-72*w.b*w.c*w.s,
   0,
   0,
   0,
   0⟩

theorem projected7_eval (w : Point R) (t c s : R) :
    (projected7 w).eval false t c s=value7 (disturb w t c s) := by
  simp only [projected7,Slice.eval,value7,disturb,Bool.false_eq_true,ite_false]
  ring

theorem projected7_map (u : R→+*E) (w : Point R) :
    (projected7 w).map u=projected7 (Point.map u w) := by
  simp [projected7,Slice.map,Point.map,map_ofNat]

#print axioms projected7
#print axioms projected7_eval
#print axioms projected7_map

def projected8 (w : Point R) : Slice R :=
  ⟨w.L*w.d^5+36*w.a*w.d^6-2*w.d^5*w.f,
   4*w.L*w.d^3*w.t+168*w.a*w.d^4*w.t-8*w.d^3*w.f*w.t,
   3*w.L*w.d*w.t^2+108*w.a*w.d^2*w.t^2-18*w.d*w.f*w.t^2,
   3*w.L*w.c*w.d^2+120*w.a*w.c*w.d^3-6*w.c*w.d^2*w.f,
   -3*w.d^4*w.s,
   0,
   -18*w.d^2*w.s*w.t,
   -12*w.c*w.d*w.s,
   -24*w.a*w.t^3,
   -6*w.c*w.f*w.t,
   -9*w.s*w.t^2,
   0⟩

theorem projected8_eval (w : Point R) (t c s : R) :
    (projected8 w).eval true t c s=value8 (disturb w t c s) := by
  simp only [projected8,Slice.eval,value8,disturb,ite_true]
  ring

theorem projected8_map (u : R→+*E) (w : Point R) :
    (projected8 w).map u=projected8 (Point.map u w) := by
  simp [projected8,Slice.map,Point.map,map_ofNat]

#print axioms projected8
#print axioms projected8_eval
#print axioms projected8_map
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
open Polynomial
noncomputable section
set_option maxHeartbeats 17000000
set_option maxRecDepth 28000
variable {R E K Γ : Type} [CommRing R] [CommRing E] [Field K]
    [LinearOrderedCommGroupWithZero Γ]

def projected9 (w : Point R) : Slice R :=
  ⟨126*w.P*w.a*w.d^4*w.f+3*w.Q*w.d^5+108*w.b*w.d^6-972*w.P*w.a^2*w.d^5-4*w.P*w.d^3*w.f^2
    -6*w.d^5*w.g,
   252*w.P*w.a*w.d^2*w.f*w.t+12*w.Q*w.d^3*w.t+504*w.b*w.d^4*w.t-18*w.P*w.d*w.f^2*w.t
    -24*w.d^3*w.g*w.t,
   540*w.P*w.a^2*w.d*w.t^2+9*w.Q*w.d*w.t^2+324*w.b*w.d^2*w.t^2-54*w.P*w.a*w.f*w.t^2
    -54*w.d*w.g*w.t^2,
   540*w.P*w.a^2*w.c*w.d^2+9*w.Q*w.c*w.d^2+360*w.b*w.c*w.d^3-3*w.P*w.c*w.f^2
    -18*w.c*w.d^2*w.g,
   288*w.P*w.a*w.d^3*w.s-18*w.P*w.d^2*w.f*w.s-9*w.d^4*w.r,
   -18*w.P*w.d*w.s^2,
   -18*w.P*w.f*w.s*w.t-54*w.d^2*w.r*w.t,
   -36*w.P*w.a*w.c*w.s-36*w.c*w.d*w.r,
   -72*w.b*w.t^3,
   -18*w.c*w.g*w.t,
   -27*w.r*w.t^2,
   0⟩

theorem projected9_eval (w : Point R) (t c s : R) :
    (projected9 w).eval true t c s=value9 (disturb w t c s) := by
  simp only [projected9,Slice.eval,value9,disturb,ite_true]
  ring

theorem projected9_map (u : R→+*E) (w : Point R) :
    (projected9 w).map u=projected9 (Point.map u w) := by
  simp [projected9,Slice.map,Point.map,map_ofNat]

#print axioms projected9
#print axioms projected9_eval
#print axioms projected9_map

def projected10 (w : Point R) : Slice R :=
  ⟨24*w.L*w.b*w.d^5+10320*w.P*w.a^3*w.d^5+112*w.P*w.a*w.d^3*w.f^2+24*w.Q*w.a*w.d^5
    +3072*w.a*w.b*w.d^6+20*w.d^4*w.f*w.g-2*w.L*w.d^4*w.g-1914*w.P*w.a^2*w.d^4*w.f
    -2*w.P*w.d^2*w.f^3-2*w.Q*w.d^4*w.f-252*w.a*w.d^5*w.g-252*w.b*w.d^5*w.f-2*w.d^6*w.n
    -w.d^5*w.e,
   12*w.L*w.d^2*w.g*w.t+1332*w.P*w.a^2*w.d^2*w.f*w.t+12*w.Q*w.d^2*w.f*w.t
    +672*w.a*w.d^3*w.g*w.t+672*w.b*w.d^3*w.f*w.t-168*w.L*w.b*w.d^3*w.t
    -11760*w.P*w.a^3*w.d^3*w.t-36*w.P*w.a*w.d*w.f^2*w.t-168*w.Q*w.a*w.d^3*w.t
    -11904*w.a*w.b*w.d^4*w.t-20*w.d^4*w.n*w.t-14*w.d^3*w.e*w.t-36*w.d^2*w.f*w.g*w.t,
   36*w.L*w.b*w.d*w.t^2+1440*w.P*w.a^3*w.d*w.t^2+36*w.Q*w.a*w.d*w.t^2
    +4176*w.a*w.b*w.d^2*w.t^2+24*w.d^2*w.n*w.t^2+9*w.d*w.e*w.t^2-54*w.P*w.a^2*w.f*w.t^2
    -108*w.a*w.d*w.g*w.t^2-108*w.b*w.d*w.f*w.t^2,
   4*w.L*w.c*w.d*w.g+240*w.P*w.a^2*w.c*w.d*w.f+4*w.Q*w.c*w.d*w.f+204*w.a*w.c*w.d^2*w.g
    +204*w.b*w.c*w.d^2*w.f-54*w.L*w.b*w.c*w.d^2-2280*w.P*w.a^3*w.c*w.d^2
    -6*w.P*w.a*w.c*w.f^2-54*w.Q*w.a*w.c*w.d^2-3600*w.a*w.b*w.c*w.d^3-10*w.c*w.d^3*w.n
    -6*w.c*w.d^2*w.e-12*w.c*w.d*w.f*w.g,
   204*w.P*w.a*w.d^2*w.f*w.s+28*w.d^3*w.f*w.r+28*w.d^3*w.g*w.s-2*w.L*w.d^3*w.r
    -1680*w.P*w.a^2*w.d^3*w.s-6*w.P*w.d*w.f^2*w.s-2*w.Q*w.d^3*w.s-354*w.a*w.d^4*w.r
    -354*w.b*w.d^4*w.s,
   60*w.P*w.a*w.d*w.s^2+36*w.d^2*w.r*w.s-4*w.P*w.f*w.s^2,
   12*w.L*w.d*w.r*w.t+720*w.P*w.a^2*w.d*w.s*w.t+12*w.Q*w.d*w.s*w.t+612*w.a*w.d^2*w.r*w.t
    +612*w.b*w.d^2*w.s*w.t-36*w.P*w.a*w.f*w.s*w.t-36*w.d*w.f*w.r*w.t-36*w.d*w.g*w.s*w.t,
   4*w.L*w.c*w.r+60*w.P*w.a^2*w.c*w.s+4*w.Q*w.c*w.s+120*w.a*w.c*w.d*w.r
    +120*w.b*w.c*w.d*w.s-8*w.c*w.f*w.r-8*w.c*w.g*w.s,
   2*w.n*w.t^3-48*w.a*w.b*w.t^3,
   12*w.L*w.b*w.c*w.t+240*w.P*w.a^3*w.c*w.t+12*w.Q*w.a*w.c*w.t+1440*w.a*w.b*w.c*w.d*w.t
    +12*w.c*w.d*w.n*w.t+4*w.c*w.e*w.t-36*w.a*w.c*w.g*w.t-36*w.b*w.c*w.f*w.t,
   -54*w.a*w.r*w.t^2-54*w.b*w.s*w.t^2,
   -24*w.r*w.s*w.t⟩

theorem projected10_eval (w : Point R) (t c s : R) :
    (projected10 w).eval true t c s=value10 (disturb w t c s) := by
  simp only [projected10,Slice.eval,value10,disturb,ite_true]
  ring

theorem projected10_map (u : R→+*E) (w : Point R) :
    (projected10 w).map u=projected10 (Point.map u w) := by
  simp [projected10,Slice.map,Point.map,map_ofNat]

#print axioms projected10
#print axioms projected10_eval
#print axioms projected10_map
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
