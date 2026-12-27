import SecondPoleLinkPeakExtraOcticSharp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
variable {R S : Type} [CommRing R] [CommRing S]


def bend (j : Bool) (w : Point R) (τ : R) : Point R :=
  if j then
    ⟨τ*w.b,τ*w.a,w.g,τ*w.f,w.r,τ*w.s,w.t,w.c,w.n,τ*w.e,τ^2*w.P,w.Q,w.L,τ*w.d⟩
  else
    ⟨τ*w.a,τ*w.b,τ*w.f,w.g,τ*w.s,w.r,w.t,w.c,w.n,τ*w.e,τ^2*w.P,w.L,w.Q,τ*w.d⟩

theorem map_bend (φ : R →+* S) (j : Bool) (w : Point R) (τ : R) :
    Point.map φ (bend j w τ)=bend j (Point.map φ w) (φ τ) := by
  cases j <;> simp [bend,Point.map]

#print axioms bend
#print axioms map_bend

def row0 (_j : Bool) (w : Point R) (_X _U : R) :=
  2*w.f*w.g

theorem map_row0 (φ : R →+* S) (j : Bool) (w : Point R) (X U : R) :
    φ (row0 j w X U)=row0 j (Point.map φ w) (φ X) (φ U) := by
  simp [row0,Point.map,map_ofNat]

#print axioms row0
#print axioms map_row0

def row1 (j : Bool) (w : Point R) (X U : R) :=
  if j then w.P*w.f^2-3*w.Q*w.d^2+X*valueB1 w+X^2*valueB2 w-24*X^3*w.b-3*X*w.r+3*U*w.g
    else -3*w.L*w.d^2+X*valueA1 w+X^2*valueA2 w-24*X^3*w.a-3*X*w.s+3*U*w.f

theorem map_row1 (φ : R →+* S) (j : Bool) (w : Point R) (X U : R) :
    φ (row1 j w X U)=row1 j (Point.map φ w) (φ X) (φ U) := by
  cases j
  · simp [row1,valueA1,valueA2,Point.map,map_ofNat]
  simp [row1,valueB1,valueB2,Point.map,map_ofNat]

#print axioms row1
#print axioms map_row1

def row2 (j : Bool) (w : Point R) (X U : R) :=
  if j then valueA0 w+X*valueA1 w+X^2*valueA2 w-24*X^3*w.a-3*X*w.s+3*U*w.f
    else valueB0 w+X*valueB1 w+X^2*valueB2 w-24*X^3*w.b-3*X*w.r+3*U*w.g

theorem map_row2 (φ : R →+* S) (j : Bool) (w : Point R) (X U : R) :
    φ (row2 j w X U)=row2 j (Point.map φ w) (φ X) (φ U) := by
  cases j
  · simp [row2,valueB0,valueB1,valueB2,Point.map,map_ofNat]
  simp [row2,valueA0,valueA1,valueA2,Point.map,map_ofNat]

#print axioms row2
#print axioms map_row2

def row3 (_j : Bool) (w : Point R) (X _U : R) :=
  valueM0 w+X*valueM1 w

theorem map_row3 (φ : R →+* S) (j : Bool) (w : Point R) (X U : R) :
    φ (row3 j w X U)=row3 j (Point.map φ w) (φ X) (φ U) := by
  simp [row3,valueM0,valueM1,Point.map,map_ofNat]

#print axioms row3
#print axioms map_row3

def row4 (_j : Bool) (w : Point R) (_X _U : R) :=
  value4 w

theorem map_row4 (φ : R →+* S) (j : Bool) (w : Point R) (X U : R) :
    φ (row4 j w X U)=row4 j (Point.map φ w) (φ X) (φ U) := by
  simp [row4,value4,Point.map,map_ofNat]

#print axioms row4
#print axioms map_row4

def row5 (j : Bool) (w : Point R) (_X _U : R) :=
  if j then value6 w
    else value5 w

theorem map_row5 (φ : R →+* S) (j : Bool) (w : Point R) (X U : R) :
    φ (row5 j w X U)=row5 j (Point.map φ w) (φ X) (φ U) := by
  cases j
  · simp [row5,value5,Point.map,map_ofNat]
  simp [row5,value6,Point.map,map_ofNat]

#print axioms row5
#print axioms map_row5

def row7 (_j : Bool) (w : Point R) (_X _U : R) :=
  value7 w

theorem map_row7 (φ : R →+* S) (j : Bool) (w : Point R) (X U : R) :
    φ (row7 j w X U)=row7 j (Point.map φ w) (φ X) (φ U) := by
  simp [row7,value7,Point.map,map_ofNat]

#print axioms row7
#print axioms map_row7

def row8 (j : Bool) (w : Point R) (_X _U : R) :=
  if j then value9 w
    else value8 w

theorem map_row8 (φ : R →+* S) (j : Bool) (w : Point R) (X U : R) :
    φ (row8 j w X U)=row8 j (Point.map φ w) (φ X) (φ U) := by
  cases j
  · simp [row8,value8,Point.map,map_ofNat]
  simp [row8,value9,Point.map,map_ofNat]

#print axioms row8
#print axioms map_row8

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

structure Errors (v : Valuation K Γ) (Δ : Γ) (j : Bool) (w : Point K) (X U : K) : Prop where
  r0 : v (row0 j w X U)<Δ
  r1 : v (row1 j w X U)<Δ^2
  r2 : v (row2 j w X U)<Δ
  r3 : v (row3 j w X U)<Δ
  r4 : v (row4 j w X U)<Δ
  r5 : v (row5 j w X U)<Δ
  r7 : v (row7 j w X U)<Δ
  r8 : v (row8 j w X U)<Δ

#print axioms Errors
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
variable {R S : Type} [CommRing R] [CommRing S]


def base0 (_j : Bool) (w : Point R) (_X _U : R) :=
  2*w.f*w.g

theorem map_base0 (φ : R →+* S) (j : Bool) (w : Point R) (X U : R) :
    φ (base0 j w X U)=base0 j (Point.map φ w) (φ X) (φ U) := by
  simp [base0,Point.map,map_ofNat]

#print axioms base0
#print axioms map_base0

def base1 (j : Bool) (w : Point R) (X U : R) :=
  (if j then w.P*w.g^2
    else 0)-w.Q*X^2-3*w.Q*X*w.d-3*w.Q*w.d^2+3*U*w.f-3*X*w.s

theorem map_base1 (φ : R →+* S) (j : Bool) (w : Point R) (X U : R) :
    φ (base1 j w X U)=base1 j (Point.map φ w) (φ X) (φ U) := by
  cases j <;> simp [base1,Point.map,map_ofNat]

#print axioms base1
#print axioms map_base1

def base2 (_j : Bool) (w : Point R) (X U : R) :=
  3*U*w.g-3*X*w.r

theorem map_base2 (φ : R →+* S) (j : Bool) (w : Point R) (X U : R) :
    φ (base2 j w X U)=base2 j (Point.map φ w) (φ X) (φ U) := by
  simp [base2,Point.map,map_ofNat]

#print axioms base2
#print axioms map_base2

def base3 (_j : Bool) (w : Point R) (X _U : R) :=
  -8*w.Q*X*w.g-16*w.Q*w.d*w.g

theorem map_base3 (φ : R →+* S) (j : Bool) (w : Point R) (X U : R) :
    φ (base3 j w X U)=base3 j (Point.map φ w) (φ X) (φ U) := by
  simp [base3,Point.map,map_ofNat]

#print axioms base3
#print axioms map_base3

def base4 (_j : Bool) (w : Point R) (_X _U : R) :=
  -9*w.c*w.e-18*w.f*w.g*w.t+54*w.r*w.s

theorem map_base4 (φ : R →+* S) (j : Bool) (w : Point R) (X U : R) :
    φ (base4 j w X U)=base4 j (Point.map φ w) (φ X) (φ U) := by
  simp [base4,Point.map,map_ofNat]

#print axioms base4
#print axioms map_base4

def base5 (_j : Bool) (w : Point R) (_X _U : R) :=
  6*w.c*w.s-3*w.f*w.t^2

theorem map_base5 (φ : R →+* S) (j : Bool) (w : Point R) (X U : R) :
    φ (base5 j w X U)=base5 j (Point.map φ w) (φ X) (φ U) := by
  simp [base5,Point.map,map_ofNat]

#print axioms base5
#print axioms map_base5

def base7 (_j : Bool) (w : Point R) (_X _U : R) :=
  18*w.L*w.a*w.t^2+18*w.Q*w.b*w.t^2+12*w.Q*w.d*w.g*w.t-72*w.a*w.c*w.r-108*w.a*w.g*w.t^2-12*w.c*w.f*w.g+18*w.d*w.n*w.t^2+9*w.e*w.t^2-36*w.f*w.r*w.t-36*w.g*w.s*w.t

theorem map_base7 (φ : R →+* S) (j : Bool) (w : Point R) (X U : R) :
    φ (base7 j w X U)=base7 j (Point.map φ w) (φ X) (φ U) := by
  simp [base7,Point.map,map_ofNat]

#print axioms base7
#print axioms map_base7

def base8 (j : Bool) (w : Point R) (_X _U : R) :=
  (if j then 3
    else 1)*(3*w.Q*w.d*w.t^2-24*w.a*w.t^3-6*w.c*w.f*w.t-9*w.s*w.t^2)

theorem map_base8 (φ : R →+* S) (j : Bool) (w : Point R) (X U : R) :
    φ (base8 j w X U)=base8 j (Point.map φ w) (φ X) (φ U) := by
  cases j <;> simp [base8,Point.map,map_ofNat]

#print axioms base8
#print axioms map_base8


structure Limits (j : Bool) (w : Point R) (X U : R) : Prop where
  r0 : base0 j w X U=0
  r1 : base1 j w X U=0
  r2 : base2 j w X U=0
  r3 : base3 j w X U=0
  r4 : base4 j w X U=0
  r5 : base5 j w X U=0
  r7 : base7 j w X U=0
  r8 : base8 j w X U=0

#print axioms Limits
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
variable {R S : Type} [CommRing R] [CommRing S]

theorem split0 (j : Bool) (w : Point R) (τ X U : R) :
    ∃ b : R, row0 j (bend j w τ) (τ*X) (τ*U)=τ*(base0 j w X U+τ*b) := by
  cases j
  · refine ⟨0,?_⟩
    simp [row0,base0,bend]
    ring
  · refine ⟨0,?_⟩
    simp [row0,base0,bend]
    ring

#print axioms split0

theorem split1 (j : Bool) (w : Point R) (τ X U : R) :
    ∃ b : R, row1 j (bend j w τ) (τ*X) (τ*U)=τ^2*(base1 j w X U+τ*b) := by
  cases j
  · refine ⟨15*X*w.d*w.f+5*X^2*w.f-24*X^3*τ*w.a-120*X^2*τ*w.a*w.d
      -180*X*τ*w.a*w.d^2,?_⟩
    simp [row1,base1,bend,valueA1,valueA2]
    ring
  · refine ⟨15*X*w.d*w.f+5*X^2*w.f-24*X^3*τ*w.a-60*w.P*X^2*τ^3*w.b^2
      -120*X^2*τ*w.a*w.d-180*w.P*X*τ^3*w.b^2*w.d-180*X*τ*w.a*w.d^2,?_⟩
    simp [row1,base1,bend,valueB1,valueB2]
    ring

#print axioms split1

theorem split2 (j : Bool) (w : Point R) (τ X U : R) :
    ∃ b : R, row2 j (bend j w τ) (τ*X) (τ*U)=τ*(base2 j w X U+τ*b) := by
  cases j
  · refine ⟨15*X*w.d*w.g+6*w.d^2*w.g+5*X^2*w.g+w.P*τ^2*w.f^2
      -w.L*X^2-3*w.L*X*w.d-3*w.L*w.d^2-24*X^3*τ^2*w.b
      -60*w.P*X^2*τ^4*w.a^2-120*X^2*τ^2*w.b*w.d-120*τ^2*w.b*w.d^3-180*w.P*X*τ^4*w.a^2*w.d
      -180*w.P*τ^4*w.a^2*w.d^2-180*X*τ^2*w.b*w.d^2,?_⟩
    simp [row2,base2,bend,valueB0,valueB1,valueB2]
    ring
  · refine ⟨15*X*w.d*w.g+6*w.d^2*w.g+5*X^2*w.g-w.L*X^2
      -3*w.L*X*w.d-3*w.L*w.d^2-24*X^3*τ^2*w.b-120*X^2*τ^2*w.b*w.d
      -120*τ^2*w.b*w.d^3-180*X*τ^2*w.b*w.d^2,?_⟩
    simp [row2,base2,bend,valueA0,valueA1,valueA2]
    ring

#print axioms split2

theorem split3 (j : Bool) (w : Point R) (τ X U : R) :
    ∃ b : R, row3 j (bend j w τ) (τ*X) (τ*U)=τ*(base3 j w X U+τ*b) := by
  cases j
  · refine ⟨14400*τ^3*w.a*w.b*w.d^3+11520*X*τ^3*w.a*w.b*w.d^2+9120*w.P*τ^5*w.a^3*w.d^2+7200*w.P*X*τ^5*w.a^3*w.d
      +216*w.L*τ*w.a*w.d^2+216*w.Q*τ*w.b*w.d^2+120*w.L*X*τ*w.a*w.d+120*w.Q*X*τ*w.b*w.d
      +48*w.d*w.f*w.g+40*τ*w.d^3*w.n+32*X*w.f*w.g+24*w.P*τ^3*w.a*w.f^2
      -8*w.L*X*w.f-16*w.L*w.d*w.f-24*X*τ*w.d^2*w.n-480*w.P*X*τ^4*w.a^2*w.f
      -600*X*τ^2*w.b*w.d*w.f-600*X*τ*w.a*w.d*w.g-816*τ^2*w.b*w.d^2*w.f-816*τ*w.a*w.d^2*w.g
      -960*w.P*τ^4*w.a^2*w.d*w.f,?_⟩
    simp [row3,base3,bend,valueM0,valueM1]
    ring
  · refine ⟨14400*τ^3*w.a*w.b*w.d^3+11520*X*τ^3*w.a*w.b*w.d^2+9120*w.P*τ^5*w.b^3*w.d^2+7200*w.P*X*τ^5*w.b^3*w.d
      +216*w.L*τ*w.a*w.d^2+216*w.Q*τ*w.b*w.d^2+120*w.L*X*τ*w.a*w.d+120*w.Q*X*τ*w.b*w.d
      +48*w.d*w.f*w.g+40*τ*w.d^3*w.n+32*X*w.f*w.g+24*w.P*τ*w.b*w.g^2
      -8*w.L*X*w.f-16*w.L*w.d*w.f-24*X*τ*w.d^2*w.n-480*w.P*X*τ^3*w.b^2*w.g
      -600*X*τ^2*w.b*w.d*w.f-600*X*τ*w.a*w.d*w.g-816*τ^2*w.b*w.d^2*w.f-816*τ*w.a*w.d^2*w.g
      -960*w.P*τ^3*w.b^2*w.d*w.g,?_⟩
    simp [row3,base3,bend,valueM0,valueM1]
    ring

#print axioms split3

theorem split4 (j : Bool) (w : Point R) (τ X U : R) :
    ∃ b : R, row4 j (bend j w τ) (τ*X) (τ*U)=τ*(base4 j w X U+τ*b) := by
  cases j
  · refine ⟨3240*τ^2*w.a*w.b*w.d^2*w.t+1080*w.P*τ^4*w.a^3*w.d*w.t+540*w.P*τ^5*w.a^2*w.d^2*w.f+360*τ^3*w.b*w.d^3*w.f
      +360*τ^2*w.a*w.d^3*w.g+54*w.L*w.a*w.d*w.t+54*w.Q*w.b*w.d*w.t+27*w.d^2*w.n*w.t
      +9*w.L*τ*w.d^2*w.f+9*w.Q*w.d^2*w.g-w.P*τ^3*w.f^3-18*τ^2*w.d^4*w.n
      -18*τ^2*w.d^3*w.e-18*τ*w.d^2*w.f*w.g-126*w.L*τ^2*w.a*w.d^3-126*w.Q*τ^2*w.b*w.d^3
      -5400*w.P*τ^6*w.a^3*w.d^3-6480*τ^4*w.a*w.b*w.d^4,?_⟩
    simp [row4,base4,bend,value4]
    ring
  · refine ⟨3240*τ^2*w.a*w.b*w.d^2*w.t+1080*w.P*τ^4*w.b^3*w.d*w.t+540*w.P*τ^4*w.b^2*w.d^2*w.g+360*τ^3*w.b*w.d^3*w.f
      +360*τ^2*w.a*w.d^3*w.g+54*w.L*w.a*w.d*w.t+54*w.Q*w.b*w.d*w.t+27*w.d^2*w.n*w.t
      +9*w.L*τ*w.d^2*w.f+9*w.Q*w.d^2*w.g-w.P*w.g^3-18*τ^2*w.d^4*w.n
      -18*τ^2*w.d^3*w.e-18*τ*w.d^2*w.f*w.g-126*w.L*τ^2*w.a*w.d^3-126*w.Q*τ^2*w.b*w.d^3
      -5400*w.P*τ^6*w.b^3*w.d^3-6480*τ^4*w.a*w.b*w.d^4,?_⟩
    simp [row4,base4,bend,value4]
    ring

#print axioms split4

theorem split5 (j : Bool) (w : Point R) (τ X U : R) :
    ∃ b : R, row5 j (bend j w τ) (τ*X) (τ*U)=τ*(base5 j w X U+τ*b) := by
  cases j
  · refine ⟨120*τ^2*w.a*w.d^3*w.t+12*τ^2*w.d^3*w.s+7*τ^3*w.d^4*w.f+3*w.Q*w.d^2*w.t
      -2*w.Q*τ^2*w.d^4-6*τ*w.d^2*w.f*w.t-96*τ^4*w.a*w.d^5,?_⟩
    simp [row5,base5,bend,value5]
    ring
  · refine ⟨180*w.P*τ^4*w.b^2*w.d^2*w.t+120*τ^2*w.a*w.d^3*w.t+40*w.P*τ^4*w.b*w.d^3*w.g+12*τ^2*w.d^3*w.s
      +7*τ^3*w.d^4*w.f+3*w.P*w.r^2+3*w.Q*w.d^2*w.t-w.P*τ^2*w.d^2*w.g^2
      -w.P*w.g^2*w.t-2*w.Q*τ^2*w.d^4-6*τ*w.d^2*w.f*w.t-96*τ^4*w.a*w.d^5
      -360*w.P*τ^6*w.b^2*w.d^4,?_⟩
    simp [row5,base5,bend,value6]
    ring

#print axioms split5

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
variable {R S : Type} [CommRing R] [CommRing S]

theorem split7 (j : Bool) (w : Point R) (τ X U : R) :
    ∃ b : R, row7 j (bend j w τ) (τ*X) (τ*U)=τ*(base7 j w X U+τ*b) := by
  cases j
  · refine ⟨2160*τ^2*w.a*w.b*w.c*w.d^2+2160*τ*w.a*w.b*w.d*w.t^2+1080*w.P*τ^5*w.a^2*w.d^2*w.s+720*w.P*τ^4*w.a^3*w.c*w.d
      +720*w.P*τ^4*w.a^2*w.d*w.f*w.t+576*τ^3*w.b*w.d^3*w.s+576*τ^2*w.a*w.d^3*w.r+504*τ^2*w.b*w.d^2*w.f*w.t
      +504*τ*w.a*w.d^2*w.g*w.t+360*w.P*τ^3*w.a^3*w.t^2+252*τ^4*w.b*w.d^4*w.f+252*τ^3*w.a*w.d^4*w.g
      +84*w.P*τ^5*w.a*w.d^2*w.f^2+36*w.L*w.a*w.c*w.d+36*w.Q*w.b*w.c*w.d+24*τ*w.d^3*w.n*w.t
      +18*w.L*τ*w.d^2*w.s+18*w.Q*w.d^2*w.r+18*τ*w.d^2*w.e*w.t+18*w.c*w.d^2*w.n
      +12*w.L*w.d*w.f*w.t+12*w.c*w.d*w.e+8*w.L*τ^2*w.d^3*w.f+8*w.Q*τ*w.d^3*w.g
      +6*τ^3*w.d^5*w.n+3*τ^3*w.d^4*w.e-4*w.P*τ^4*w.d*w.f^3-6*w.P*τ^3*w.f^2*w.s
      -16*τ^2*w.d^3*w.f*w.g-36*w.P*τ^3*w.a*w.f^2*w.t-36*w.P*τ^3*w.a*w.s^2-36*τ*w.d^2*w.f*w.r
      -36*τ*w.d^2*w.g*w.s-72*w.b*w.c*w.s-72*w.d*w.f*w.g*w.t-72*w.d*w.r*w.s
      -108*w.b*w.f*w.t^2-126*w.L*τ^3*w.a*w.d^4-126*w.Q*τ^3*w.b*w.d^4-1440*w.P*τ^5*w.a^3*w.d^2*w.t
      -3888*τ^5*w.a*w.b*w.d^5-5400*w.P*τ^7*w.a^3*w.d^4,?_⟩
    simp [row7,base7,bend,value7]
    ring
  · refine ⟨2160*τ^2*w.a*w.b*w.c*w.d^2+2160*τ*w.a*w.b*w.d*w.t^2+1080*w.P*τ^4*w.b^2*w.d^2*w.r+720*w.P*τ^4*w.b^3*w.c*w.d
      +720*w.P*τ^3*w.b^2*w.d*w.g*w.t+576*τ^3*w.b*w.d^3*w.s+576*τ^2*w.a*w.d^3*w.r+504*τ^2*w.b*w.d^2*w.f*w.t
      +504*τ*w.a*w.d^2*w.g*w.t+360*w.P*τ^3*w.b^3*w.t^2+252*τ^4*w.b*w.d^4*w.f+252*τ^3*w.a*w.d^4*w.g
      +84*w.P*τ^3*w.b*w.d^2*w.g^2+36*w.L*w.a*w.c*w.d+36*w.Q*w.b*w.c*w.d+24*τ*w.d^3*w.n*w.t
      +18*w.L*τ*w.d^2*w.s+18*w.Q*w.d^2*w.r+18*τ*w.d^2*w.e*w.t+18*w.c*w.d^2*w.n
      +12*w.L*w.d*w.f*w.t+12*w.c*w.d*w.e+8*w.L*τ^2*w.d^3*w.f+8*w.Q*τ*w.d^3*w.g
      +6*τ^3*w.d^5*w.n+3*τ^3*w.d^4*w.e-4*w.P*τ*w.d*w.g^3-6*w.P*w.g^2*w.r
      -16*τ^2*w.d^3*w.f*w.g-36*w.P*τ*w.b*w.g^2*w.t-36*w.P*τ*w.b*w.r^2-36*τ*w.d^2*w.f*w.r
      -36*τ*w.d^2*w.g*w.s-72*w.b*w.c*w.s-72*w.d*w.f*w.g*w.t-72*w.d*w.r*w.s
      -108*w.b*w.f*w.t^2-126*w.L*τ^3*w.a*w.d^4-126*w.Q*τ^3*w.b*w.d^4-1440*w.P*τ^5*w.b^3*w.d^2*w.t
      -3888*τ^5*w.a*w.b*w.d^5-5400*w.P*τ^7*w.b^3*w.d^4,?_⟩
    simp [row7,base7,bend,value7]
    ring

#print axioms split7

theorem split8 (j : Bool) (w : Point R) (τ X U : R) :
    ∃ b : R, row8 j (bend j w τ) (τ*X) (τ*U)=τ*(base8 j w X U+τ*b) := by
  cases j
  · refine ⟨168*τ^3*w.a*w.d^4*w.t+120*τ^2*w.a*w.c*w.d^3+108*τ*w.a*w.d^2*w.t^2+36*τ^5*w.a*w.d^6
      +4*w.Q*τ*w.d^3*w.t+3*w.Q*w.c*w.d^2+w.Q*τ^3*w.d^5-2*τ^4*w.d^5*w.f
      -3*τ^3*w.d^4*w.s-6*τ*w.c*w.d^2*w.f-8*τ^2*w.d^3*w.f*w.t-12*w.c*w.d*w.s
      -18*τ*w.d^2*w.s*w.t-18*w.d*w.f*w.t^2,?_⟩
    simp [row8,base8,bend,value8]
    ring
  · refine ⟨540*w.P*τ^4*w.b^2*w.c*w.d^2+540*w.P*τ^3*w.b^2*w.d*w.t^2+504*τ^3*w.a*w.d^4*w.t+360*τ^2*w.a*w.c*w.d^3
      +324*τ*w.a*w.d^2*w.t^2+288*w.P*τ^4*w.b*w.d^3*w.r+252*w.P*τ^3*w.b*w.d^2*w.g*w.t+126*w.P*τ^5*w.b*w.d^4*w.g
      +108*τ^5*w.a*w.d^6+12*w.Q*τ*w.d^3*w.t+9*w.Q*w.c*w.d^2+3*w.Q*τ^3*w.d^5
      -3*w.P*w.c*w.g^2-4*w.P*τ^3*w.d^3*w.g^2-6*τ^4*w.d^5*w.f-9*τ^3*w.d^4*w.s
      -18*w.P*τ^2*w.d^2*w.g*w.r-18*w.P*τ*w.d*w.g^2*w.t-18*w.P*τ*w.d*w.r^2-18*w.P*w.g*w.r*w.t
      -18*τ*w.c*w.d^2*w.f-24*τ^2*w.d^3*w.f*w.t-36*w.P*τ*w.b*w.c*w.r-36*w.c*w.d*w.s
      -54*w.P*τ*w.b*w.g*w.t^2-54*τ*w.d^2*w.s*w.t-54*w.d*w.f*w.t^2-972*w.P*τ^7*w.b^2*w.d^5,?_⟩
    simp [row8,base8,bend,value9]
    ring

#print axioms split8

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
variable {R S : Type} [CommRing R] [CommRing S]

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Δ δ J : Γ}


theorem approx {μ x u M c₀ c₁ c₂ a f s : K} (A B C : K) (n : M≠0)
    (h : v (μ*x)≤Δ) (l : 0<Δ) (e : Δ*δ≤J) (k : Δ^2≤J)
    (h0 : v (μ^3*c₀/M-A)<J)
    (h1 : v (μ^2*c₁/M-B)<δ)
    (h2 : v (μ^1*c₂/M-C)<1)
    (row : c₀+x*c₁+x^2*c₂+x^3*a+f*u-x*s=0) :
    v (A+μ*x*B+(μ*x)^2*C+(μ*x)^3*(a/M)+μ^2*u*(μ*f/M)-μ*x*(μ^2*s/M))<J := by
  have p : v ((μ*x)*(μ^2*c₁/M-B))<J := by
    rw [map_mul]
    exact ((mul_le_mul_of_nonneg_right h zero_le).trans_lt (mul_lt_mul_of_pos_left h1 l)).trans_le e
  have q : v ((μ*x)^2*(μ^1*c₂/M-C))<J := by
    rw [map_mul,map_pow]
    exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le h _) zero_le).trans_lt
      (mul_lt_of_lt_one_right (pow_pos l _) h2)).trans_le k
  have z := v.map_add_lt (v.map_add_lt h0 p) q
  rw [show A+μ*x*B+(μ*x)^2*C+(μ*x)^3*(a/M)+μ^2*u*(μ*f/M)-μ*x*(μ^2*s/M)=
      -(μ^3*c₀/M-A+μ*x*(μ^2*c₁/M-B)+(μ*x)^2*(μ^1*c₂/M-C)) by
        linear_combination (norm := (field_simp;ring)) (μ^3/M)*row,v.map_neg]
  exact z

theorem prod {x y : K} (l : 0<Δ) (a : v x≤Δ) (b : v y<1) : v (x*y)<Δ := by
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_right a zero_le).trans_lt (mul_lt_of_lt_one_right l b)

theorem quadratic {x y : K} (l : 0<Δ) (s : Δ<1) (a : v x≤Δ) (b : v y≤1) :
    v (x^2*y)<Δ := by
  rw [map_mul,map_pow]
  refine (mul_le_of_le_one_right zero_le b).trans_lt ((pow_le_pow_left₀ zero_le a _).trans_lt ?_)
  rw [sq]
  exact mul_lt_of_lt_one_left l s

theorem mixed {x u A B C a f t : K}
    (l : 0<Δ) (s : Δ<1) (hx : v x≤Δ) (hu : v u≤Δ) (hc : v C≤1)
    (ha : v a≤1) (hf : v f<1) (ht : v t<1)
    (row : v (A+x*B+x^2*C+x^3*a+u*f-x*t)<Δ) :
    v (A+x*B)<Δ := by
  have z := quadratic l s hx (show v (x*a)≤1 by
    rw [map_mul];exact (mul_le_of_le_one_right zero_le ha).trans (hx.trans s.le))
  rw [pow_succ x 2,mul_assoc (x^2)] at row
  have e := v.map_sub_lt (v.map_sub_lt (v.map_sub_lt (v.map_add_lt row (prod l hx ht))
    (prod l hu hf)) z) (quadratic l s hx hc)
  rwa [sub_add_cancel,add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right] at e

theorem first {μ x f g M H k j r : K}
    (n : M≠0) (l : 0<Δ) (s : Δ<1) (hx : v (μ*x)≤Δ)
    (ht : v (H/M)≤1) (hj : v (μ*j/M)<1)
    (hr : v (μ^2*r/M)<Δ) (two : v 2=1) (six : v 6=1)
    (top : H*x^2=6*k+6*x*j)
    (hc : 3*k-2*f*g=3*r) :
    v (2*μ^2*f*g/M)<Δ := by
  have a := v.map_sub_lt (v.map_sub_lt (quadratic l s hx ht)
    (show v (6*((μ*x)*(μ*j/M)))<Δ by rw [map_mul,six,one_mul];exact prod l hx hj))
    (show v (6*(μ^2*r/M))<Δ by rw [map_mul,six,one_mul];exact hr)
  rw [show (μ*x)^2*(H/M)-6*((μ*x)*(μ*j/M))-6*(μ^2*r/M)=2*(2*μ^2*f*g/M) by
        linear_combination (norm := (field_simp;ring)) (μ^2/M)*top+2*(μ^2/M)*hc,
    map_mul,two,one_mul] at a
  exact a

#print axioms approx
#print axioms prod
#print axioms quadratic
#print axioms mixed
#print axioms first
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
variable {R S : Type} [CommRing R] [CommRing S]


variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (i : R →+* K) (φ : R →+* S)
    (zero : ∀ y, v (i y)<1 → φ y=0)

include zero in
theorem recover {τ p a z : R} (pp : 0<v (i p)) (s : v (i τ)<1)
    (m : v (i z)<v (i p)) (h : ∃ b : R, z=p*(a+τ*b)) : φ a=0 := by
  obtain ⟨b,hb⟩ := h
  rw [hb,map_mul,map_mul] at m
  have q := zero (a+τ*b)
    ((mul_lt_mul_iff_right₀ pp).mp (m.trans_eq (mul_one _).symm))
  rwa [map_add,map_mul,zero _ s,zero_mul,add_zero] at q

include zero in
theorem limits {τ : R} (pp : 0<v (i τ)) (s : v (i τ)<1) (j : Bool) (w : Point R) (X U : R)
    (h : Errors v (v (i τ)) j (Point.map i (bend j w τ)) (i (τ*X)) (i (τ*U))) :
    Limits j (Point.map φ w) (φ X) (φ U) := by
  have pp2 : 0<v (i (τ^2)) := by rw [map_pow,map_pow];exact pow_pos pp _
  constructor
  · rw [←map_base0]
    have q := h.r0
    rw [←map_row0] at q
    exact recover v i φ zero pp s q (split0 j w τ X U)
  · rw [←map_base1]
    have q := h.r1
    rw [←map_row1,←map_pow v,←map_pow i] at q
    exact recover v i φ zero pp2 s q (split1 j w τ X U)
  · rw [←map_base2]
    have q := h.r2
    rw [←map_row2] at q
    exact recover v i φ zero pp s q (split2 j w τ X U)
  · rw [←map_base3]
    have q := h.r3
    rw [←map_row3] at q
    exact recover v i φ zero pp s q (split3 j w τ X U)
  · rw [←map_base4]
    have q := h.r4
    rw [←map_row4] at q
    exact recover v i φ zero pp s q (split4 j w τ X U)
  · rw [←map_base5]
    have q := h.r5
    rw [←map_row5] at q
    exact recover v i φ zero pp s q (split5 j w τ X U)
  · rw [←map_base7]
    have q := h.r7
    rw [←map_row7] at q
    exact recover v i φ zero pp s q (split7 j w τ X U)
  · rw [←map_base8]
    have q := h.r8
    rw [←map_row8] at q
    exact recover v i φ zero pp s q (split8 j w τ X U)

#print axioms recover
#print axioms limits

variable [CharZero K]

theorem obstruction {j : Bool} {w : Point K} {X U : K} (h : Limits j w X U)
    (q : w.Q≠0) (g : w.g≠0) (t : w.t≠0) (c : w.c≠0) :
    (if j then w.P*w.g^2 else 0)=w.Q*w.d^2 ∧
    (w.d=0 → w.a=0 ∧ w.b=0 ∧ w.f=0 ∧ w.s=0 ∧ w.e=0 ∧ X=0 ∧ U=0) := by
  obtain ⟨e0,e1,e2,e3,e4,e5,e7,e8⟩ := h
  unfold base0 at e0
  unfold base1 at e1
  unfold base2 at e2
  unfold base3 at e3
  unfold base4 at e4
  unfold base5 at e5
  unfold base7 at e7
  unfold base8 at e8
  have f : w.f=0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp e0).resolve_right g)).resolve_left (by norm_num)
  have s : w.s=0 := by
    apply (mul_eq_zero.mp (show 6*w.c*w.s=0 by simpa [f] using e5)).resolve_left
    exact mul_ne_zero (by norm_num) c
  have e : w.e=0 := by
    rw [f,s] at e4
    apply (mul_eq_zero.mp (show (-9)*w.c*w.e=0 by linear_combination e4)).resolve_left
    exact mul_ne_zero (by norm_num) c
  have x : X= -2*w.d := by
    apply eq_of_sub_eq_zero
    have k : (-8*w.Q*w.g)*(X-(-2*w.d))=0 := by linear_combination e3
    exact (mul_eq_zero.mp k).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) q) g)
  constructor
  · rw [f,s,x] at e1
    linear_combination e1
  intro d
  have x0 : X=0 := by rw [x,d,mul_zero]
  have u : U=0 := by
    rw [x0] at e2
    have z : 3*U*w.g=0 := by linear_combination e2
    exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right g)).resolve_left (by norm_num)
  have a : w.a=0 := by
    have pos : (if j then (3:K) else 1)≠0 := by cases j <;> norm_num
    have m := (mul_eq_zero.mp e8).resolve_left pos
    rw [d,f,s] at m
    have z : -24*w.t^3*w.a=0 := by linear_combination m
    exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ t))
  have b : w.b=0 := by
    rw [a,f,s,e,d] at e7
    have z : 18*w.Q*w.t^2*w.b=0 := by linear_combination e7
    exact (mul_eq_zero.mp z).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) q) (pow_ne_zero _ t))
  exact ⟨a,b,f,s,e,x0,u⟩

#print axioms obstruction
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector.Turn
