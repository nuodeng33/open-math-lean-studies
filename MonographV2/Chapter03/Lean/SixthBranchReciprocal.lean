import SixthBranchDenominators

/-! Four exact monic quotients and the three required coefficients
of their remainders determine the reciprocal column. -/
namespace MF25.ReflectionSixthPacket.Source.Calc.Plan
open RatJet MultiplicationBudget MultiplicationBudget.BRowBridge Lift Polynomial
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
variable (a : Plan)

def R (j : ℕ) := Expr.lit (diff a.n a.Y a.D a.Q j)
def F1 := product a.n a.U a.H0
def F2 := product a.n a.U a.H1
def F3 := product a.n a.U a.H2

def R0 (j : ℕ) := Expr.lit (diff a.n a.Q a.V a.H0 j)
def R1 (j : ℕ) := Expr.lit (diff a.n a.F1 a.V a.H1 j)
def R2 (j : ℕ) := Expr.lit (diff a.n a.F2 a.V a.H2 j)
def R3 (j : ℕ) := Expr.lit (diff a.n a.F3 a.V a.H3 j)

def e := point a.b 5

def rev (j : ℕ) :=
  a.e*a.e*a.e*a.R0 j + a.e*a.e*a.R1 j + a.e*a.R2 j + a.R3 j

structure Quotients : Prop where
  dBound : bounded a.D=true
  qBound : bounded a.Q=true
  uBound : bounded a.U=true
  h0Bound : bounded a.H0=true
  h1Bound : bounded a.H1=true
  h2Bound : bounded a.H2=true
  h3Bound : bounded a.H3=true
  outside : check a.n 12 a.Y a.D a.Q=true
  initial : check a.n 8 a.Q a.V a.H0=true
  first : check a.n 8 a.F1 a.V a.H1=true
  second : check a.n 8 a.F2 a.V a.H2=true
  third : check a.n 8 a.F3 a.V a.H3=true

variable {a : Plan} {A : Type} [CommRing A] [Algebra ℚ A] [Nontrivial A]
    (x : ℕ → A) (hn : x 0^(a.n+1)=0) (h : a.Base)
    (g : a.Corrections) (q : a.Quotients)

include hn h in
theorem literal_V : (a.view x).V=poly x a.V := highV x hn h

include hn h in
theorem literal_W : (a.view x).W=poly x a.W := highW x hn h

include hn h g q

theorem literal_Q : (a.view x).Q=poly x a.Q := by
  rw [Division.Q,literal_D x hn h g]
  exact (division x hn (by decide) g.d q.dBound q.qBound q.outside).1

theorem read_R (j : ℕ) : (a.R j).read x=(a.view x).Remainder.coeff j := by
  rw [Division.Remainder,literal_D x hn h g]
  change _=(poly x a.Y %ₘ poly x a.D).coeff j
  rw [(division x hn (by decide) g.d q.dBound q.qBound q.outside).2]
  exact value_diff x hn _ q.dBound q.qBound j

theorem read_H0 : shiftH0 (a.view x).Q (a.view x).V=poly x a.H0 := by
  rw [shiftH0,literal_Q x hn h g q,literal_V x hn h]
  exact (division x hn (by decide) h.v h.vBound q.h0Bound q.initial).1

theorem read_R0 (j : ℕ) :
    (a.R0 j).read x=(shiftR0 (a.view x).Q (a.view x).V).coeff j := by
  rw [shiftR0,literal_Q x hn h g q,literal_V x hn h,
    (division x hn (by decide) h.v h.vBound q.h0Bound q.initial).2]
  exact value_diff x hn _ h.vBound q.h0Bound j

theorem read_H1 : shiftH1 (a.view x).Q (a.view x).V
    (wbar (a.view x).V (a.view x).W)=poly x a.H1 := by
  rw [shiftH1,read_H0 x hn h g q,literal_U x hn h g,literal_V x hn h,
    ←product_eq x hn q.uBound q.h0Bound]
  exact (division x hn (by decide) h.v h.vBound q.h1Bound q.first).1

theorem read_R1 (j : ℕ) : (a.R1 j).read x=(shiftR1 (a.view x).Q (a.view x).V
    (wbar (a.view x).V (a.view x).W)).coeff j := by
  rw [shiftR1,read_H0 x hn h g q,literal_U x hn h g,literal_V x hn h,
    ←product_eq x hn q.uBound q.h0Bound]
  change _=(poly x a.F1 %ₘ poly x a.V).coeff j
  rw [(division x hn (by decide) h.v h.vBound q.h1Bound q.first).2]
  exact value_diff x hn _ h.vBound q.h1Bound j

theorem read_H2 : shiftH2 (a.view x).Q (a.view x).V
    (wbar (a.view x).V (a.view x).W)=poly x a.H2 := by
  rw [shiftH2,read_H1 x hn h g q,literal_U x hn h g,literal_V x hn h,
    ←product_eq x hn q.uBound q.h1Bound]
  exact (division x hn (by decide) h.v h.vBound q.h2Bound q.second).1

theorem read_R2 (j : ℕ) : (a.R2 j).read x=(shiftR2 (a.view x).Q (a.view x).V
    (wbar (a.view x).V (a.view x).W)).coeff j := by
  rw [shiftR2,read_H1 x hn h g q,literal_U x hn h g,literal_V x hn h,
    ←product_eq x hn q.uBound q.h1Bound]
  change _=(poly x a.F2 %ₘ poly x a.V).coeff j
  rw [(division x hn (by decide) h.v h.vBound q.h2Bound q.second).2]
  exact value_diff x hn _ h.vBound q.h2Bound j

theorem read_R3 (j : ℕ) : (a.R3 j).read x=(shiftR3 (a.view x).Q (a.view x).V
    (wbar (a.view x).V (a.view x).W)).coeff j := by
  rw [shiftR3,read_H2 x hn h g q,literal_U x hn h g,literal_V x hn h,
    ←product_eq x hn q.uBound q.h2Bound]
  change _=(poly x a.F3 %ₘ poly x a.V).coeff j
  rw [(division x hn (by decide) h.v h.vBound q.h3Bound q.third).2]
  exact value_diff x hn _ h.vBound q.h3Bound j

theorem read_rev (j : ℕ) : (a.rev j).read x=(a.view x).rev (a.e.read x) j := by
  simp only [rev,Expr.read_add,Expr.read_mul,read_R0 x hn h g q,read_R1 x hn h g q,
    read_R2 x hn h g q,read_R3 x hn h g q,Division.rev,pow_succ,pow_zero,one_mul]

#print axioms literal_Q
#print axioms read_R
#print axioms read_R0
#print axioms read_R1
#print axioms read_R2
#print axioms read_R3
#print axioms read_rev
end MF25.ReflectionSixthPacket.Source.Calc.Plan
