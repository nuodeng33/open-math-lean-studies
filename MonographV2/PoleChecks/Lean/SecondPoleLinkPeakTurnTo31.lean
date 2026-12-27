import SecondPoleLinkPeakTurnMiddle
import SecondPoleLinkPeakTwo
import SecondPoleLinkPeakTenOrEight
import SecondPoleLinkPeakEightEnd
import SecondPoleLinkPeakEightFiniteLocal
import SecondPoleLinkPeakEightCenters
import SecondPoleLinkPeakEightDepthTerminal
import FirstPeakOcticRankAll

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MF25.BGenericSquare IsDedekindDomain
open MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000

local instance insidePeakTurnTo311 : Algebra PencilField PencilSource := pencilAlgebra familyTwo familyTwo_injective
local instance insidePeakTurnTo312 : Algebra PencilBase PencilSource := pencilBaseAlgebra familyTwo familyTwo_injective
local instance insidePeakTurnTo313 : IsScalarTower PencilBase PencilField PencilSource := pencilTower familyTwo familyTwo_injective
local instance insidePeakTurnTo314 : Module.Finite PencilField PencilSource := actualPencilFinite familyTwo familyTwo_injective
local instance insidePeakTurnTo315 : Algebra.IsSeparable PencilField PencilSource := inferInstance
local instance insidePeakTurnTo316 : Module.IsTorsionFree PencilBase PencilSource :=
  .trans_faithfulSMul PencilBase PencilField PencilSource
local notation "C₂" => SecondOriginalIntegral
local instance insidePeakTurnTo317 : IsDedekindDomain C₂ :=
  IsIntegralClosure.isDedekindDomain PencilBase PencilField PencilSource C₂
local instance insidePeakTurnTo318 : IsFractionRing C₂ PencilSource :=
  integralClosure.isFractionRing_of_finite_extension PencilField PencilSource


open MultiplicationBudget.PencilTwist
open MultiplicationBudget.PencilTwist.Terminal SecondPole
local instance insidePeakTurnTo319 (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) := secondDualRatAlgebra R


open IsLocalRing MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Tail
open MF25.ReflectionSixthPacket.Source



theorem I₂_odd_tenth_or_eighth (ι : Fintype SecondActualPrime) (h : Odd (I₂ ι)) :
    At31 leadingPoint ∨
      ∃ q : SecondActualPrime, secondGood q ∧ Odd (secondRamification q) ∧
        Odd (secondInertia q) ∧ secondEightPeak q := by
  obtain ⟨q,g,r,f,t|d⟩ := I₂_peak_pair ι h
  · exact Or.inl (second_ten_at31 q f t)
  exact Or.inr ⟨q,g,r,f,d⟩

#print axioms I₂_odd_tenth_or_eighth

theorem I₂_odd_eight_band (ι : Fintype SecondActualPrime) (h : Odd (I₂ ι)) :
    At31 leadingPoint ∨
      ∃ q : SecondActualPrime, secondGood q ∧ Odd (secondRamification q) ∧
        Odd (secondInertia q) ∧ secondEightBand q := by
  rcases I₂_odd_tenth_or_eighth ι h with t|⟨q,g,r,f,e⟩
  · exact Or.inl t
  exact Or.inr ⟨q,g,r,f,second_eight_band q f e⟩

#print axioms I₂_odd_eight_band


def secondEightRestricted (q : SecondActualPrime) : Prop :=
  let v := secondV q
  let z := secondOriginalEvenRow
  secondEightBand q ∧ (v z.t≤v z.d^2 → v z.c≤v z.d^3 → v z.x≤v z.d)

theorem I₂_odd_octic_restricted (ι : Fintype SecondActualPrime) (h : Odd (I₂ ι)) :
    At31 leadingPoint ∨
      ∃ q : SecondActualPrime, secondGood q ∧ Odd (secondRamification q) ∧
        Odd (secondInertia q) ∧ secondEightRestricted q := by
  rcases I₂_odd_eight_band ι h with y|⟨q,g,r,f,b⟩
  · exact Or.inl y
  exact Or.inr ⟨q,g,r,f,b,second_eight_bounded_x q g f b.1 b.2.1⟩

#print axioms secondEightRestricted
#print axioms I₂_odd_octic_restricted

def secondEightChart (q : SecondActualPrime) : Prop :=
  let v := secondV q
  let z := secondOriginalEvenRow
  secondEightRestricted q ∧
    ((v z.t≤v z.d^2 ∧ v z.c≤v z.d^3 ∧ v z.x≤v z.d ∧ secondOcticAffine q) ∨
      v z.d^2<v z.t)

theorem second_eight_chart (q : SecondActualPrime) (hq : secondGood q)
    (ho : Odd (secondInertia q)) (k : secondEightRestricted q) : secondEightChart q := by
  let z := secondOriginalEvenRow
  refine ⟨k,?_⟩
  rcases le_or_gt (secondV q z.t) (secondV q z.d^2) with t|t
  · have c := second_octic_c_bound hq ho k.1.1 t (k.1.2.1 t)
    exact Or.inl ⟨t,c,k.2 t c,second_octic_affine hq ho k.1.1 k.1.2.1 t c⟩
  exact Or.inr t

theorem I₂_odd_octic_chart (ι : Fintype SecondActualPrime) (h : Odd (I₂ ι)) :
    At31 leadingPoint ∨
      ∃ q : SecondActualPrime, secondGood q ∧ Odd (secondRamification q) ∧
        Odd (secondInertia q) ∧ secondEightChart q := by
  rcases I₂_odd_octic_restricted ι h with y|⟨q,g,r,f,b⟩
  · exact Or.inl y
  exact Or.inr ⟨q,g,r,f,second_eight_chart q g f b⟩

#print axioms secondEightChart
#print axioms second_eight_chart
#print axioms I₂_odd_octic_chart

/-- The three remaining octic residue systems, all stated on the
original prime and with the normalized positions retained. -/
def secondEightCandidate (q : SecondActualPrime) : Prop :=
  secondEightChart q ∧ (secondOcticAffine q ∨ secondMiddlePoint q ∨ secondDeepPoint q)

theorem I₂_odd_eight_candidate (ι : Fintype SecondActualPrime) (h : Odd (I₂ ι)) :
    At31 leadingPoint ∨
      ∃ q : SecondActualPrime, secondGood q ∧ Odd (secondRamification q) ∧
        Odd (secondInertia q) ∧ secondEightCandidate q := by
  rcases I₂_odd_octic_chart ι h with y|⟨q,g,r,f,b⟩
  · exact Or.inl y
  refine Or.inr ⟨q,g,r,f,b,?_⟩
  rcases b.2 with ⟨_,_,_,a⟩|t
  · exact Or.inl a
  exact Or.inr (second_huge_centers g f b.1.1 t)

#print axioms secondEightCandidate
#print axioms I₂_odd_eight_candidate

theorem I₂_odd_affine_or_middle (ι : Fintype SecondActualPrime) (h : Odd (I₂ ι)) :
    At31 leadingPoint ∨
      ∃ q : SecondActualPrime, secondGood q ∧ Odd (secondRamification q) ∧
        Odd (secondInertia q) ∧ secondEightChart q ∧ (secondOcticAffine q ∨ secondMiddlePoint q) := by
  rcases I₂_odd_eight_candidate ι h with t|⟨q,g,r,o,k,l⟩
  · exact Or.inl t
  refine Or.inr ⟨q,g,r,o,k,?_⟩
  rcases l with a|a|a
  · exact Or.inl a
  · exact Or.inr a
  exact (second_no_deep_point o a).elim

#print axioms I₂_odd_affine_or_middle

open MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual

theorem second_not_affine (q : SecondActualPrime) : ¬secondOcticAffine q := by
  rintro ⟨_,_,_,_,_,_,a⟩
  exact no_affine a

/-- The original second pole mass now has one remaining tenth-degree
obstruction, at an auxiliary prime over 31 in an odd number field. -/
theorem I₂_odd_leading (ι : Fintype SecondActualPrime) (h : Odd (I₂ ι)) :
    At31 leadingPoint := by
  rcases I₂_odd_affine_or_middle ι h with a|⟨q,g,_,_,_,a|b⟩
  · exact a
  · exact (second_not_affine q a).elim
  exact (second_no_middle_point g b).elim

#print axioms second_not_affine
#print axioms I₂_odd_leading
end
end MultiplicationBudget.BReflection.Semilinear
