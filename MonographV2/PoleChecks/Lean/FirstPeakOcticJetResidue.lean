import FirstPeakOcticPairedReciprocal
import FirstPeakOcticPairedIntegral
import FirstPeakReduction

/-! Specialization of simultaneous directional limits. Clear the row denominators before applying the residue map. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual.Paired
variable {K : Type} [Field K] {A : ValuationSubring K}

structure Integral (A : ValuationSubring K) (z : Point K) : Prop where
  ix : A.valuation z.x≤1
  it : A.valuation z.t≤1
  ic : A.valuation z.c≤1
  iv : A.valuation z.v≤1
  iu : A.valuation z.u≤1
  ia : A.valuation z.a≤1
  iF : A.valuation z.f≤1
  iS : A.valuation z.s≤1
  ib : A.valuation z.b≤1
  ig : A.valuation z.g≤1
  ir : A.valuation z.r≤1
  iN : A.valuation z.n≤1
  iP : A.valuation z.P≤1
  iQ : A.valuation z.Q≤1
  iL : A.valuation z.L≤1
  iZ : A.valuation z.Z≤1

def integralPoint (z : Point K) (h : Integral A z) : Point A :=
  ⟨liftTo A z.x h.ix,
   liftTo A z.t h.it,
   liftTo A z.c h.ic,
   liftTo A z.v h.iv,
   liftTo A z.u h.iu,
   liftTo A z.a h.ia,
   liftTo A z.f h.iF,
   liftTo A z.s h.iS,
   liftTo A z.b h.ib,
   liftTo A z.g h.ig,
   liftTo A z.r h.ir,
   liftTo A z.n h.iN,
   liftTo A z.P h.iP,
   liftTo A z.Q h.iQ,
   liftTo A z.L h.iL,
   liftTo A z.Z h.iZ⟩

def reduce (A : ValuationSubring K) (z : Point K) : Point (ResidueField A) :=
  ⟨red A z.x,red A z.t,red A z.c,red A z.v,red A z.u,red A z.a,red A z.f,red A z.s,red A z.b,red A z.g,red A z.r,red A z.n,red A z.P,red A z.Q,red A z.L,red A z.Z⟩

theorem up (z : Point K) (h : Integral A z) : Residual.Paired.move A.subtype (integralPoint z h)=z := rfl

theorem down (z : Point K) (h : Integral A z) :
    Residual.Paired.move (residue A) (integralPoint z h)=reduce A z := by
  have e (y : K) (hy : A.valuation y≤1) : residue A (liftTo A y hy)=red A y :=
    (red_of (liftTo A y hy)).symm
  simp only [Residual.Paired.move,integralPoint,reduce,e]

variable [CharZero K] [Algebra PencilField K] [CharZero (ResidueField A)]
    (hc : CenteredAtZero A.valuation)
include hc
omit [CharZero K] in
theorem descend {p : A} {u : K} {w : ResidueField A}
    (x : A.subtype p=54*u) (y : residue A p=54*w)
    (h : A.valuation u<1) : w=0 := by
  have k : A.valuation (54:K)=1 := by simpa using hc.integer_unit 54 (by decide)
  have z : residue A p=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    change A.valuation (A.subtype p)<1
    rw [x,map_mul,k,one_mul]
    exact h
  rw [y] at z
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)

theorem limit (z : Point K) (h : Integral A z) (e : Near A.valuation z 1 1) :
    Residual.Paired.Zero (reduce A z) := by
  constructor
  · have hi := link0 A.subtype (integralPoint z h)
    have lo := link0 (residue A) (integralPoint z h)
    rw [up] at hi
    rw [down] at lo
    exact descend hc hi lo (by simpa only [one_mul] using e.e0)
  · have hi := link1 A.subtype (integralPoint z h)
    have lo := link1 (residue A) (integralPoint z h)
    rw [up] at hi
    rw [down] at lo
    exact descend hc hi lo e.e1
  · have hi := link2 A.subtype (integralPoint z h)
    have lo := link2 (residue A) (integralPoint z h)
    rw [up] at hi
    rw [down] at lo
    exact descend hc hi lo e.e2
  · have hi := link3 A.subtype (integralPoint z h)
    have lo := link3 (residue A) (integralPoint z h)
    rw [up] at hi
    rw [down] at lo
    exact descend hc hi lo (by simpa only [one_mul] using e.e3)
  · have hi := link4 A.subtype (integralPoint z h)
    have lo := link4 (residue A) (integralPoint z h)
    rw [up] at hi
    rw [down] at lo
    exact descend hc hi lo (by simpa only [one_mul] using e.e4)
  · have hi := link5 A.subtype (integralPoint z h)
    have lo := link5 (residue A) (integralPoint z h)
    rw [up] at hi
    rw [down] at lo
    exact descend hc hi lo e.e5
  · have hi := link6 A.subtype (integralPoint z h)
    have lo := link6 (residue A) (integralPoint z h)
    rw [up] at hi
    rw [down] at lo
    exact descend hc hi lo e.e6
  · have hi := link7 A.subtype (integralPoint z h)
    have lo := link7 (residue A) (integralPoint z h)
    rw [up] at hi
    rw [down] at lo
    exact descend hc hi lo (by simpa only [one_mul] using e.e7)
  · have hi := link8 A.subtype (integralPoint z h)
    have lo := link8 (residue A) (integralPoint z h)
    rw [up] at hi
    rw [down] at lo
    exact descend hc hi lo e.e8
  · have hi := link9 A.subtype (integralPoint z h)
    have lo := link9 (residue A) (integralPoint z h)
    rw [up] at hi
    rw [down] at lo
    exact descend hc hi lo e.e9
  · have hi := link10 A.subtype (integralPoint z h)
    have lo := link10 (residue A) (integralPoint z h)
    rw [up] at hi
    rw [down] at lo
    exact descend hc hi lo (by simpa only [one_mul] using e.e10)

#print axioms up
#print axioms down
#print axioms descend
#print axioms limit
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
