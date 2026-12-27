import FirstPoleHorizontalLimitMap
import FirstPoleHorizontalActualMap
import FirstPoleHorizontalDMain
import FirstPoleFreeSigns

/-! On the first pencil every retained place of odd residue degree has an unbounded coefficient among degrees five to ten. Both horizontal directions are excluded at the original place. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 8500000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Horizontal

open Linear

open MF25.ReflectionSixthPacket.Chart
variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
variable {q : FirstPlaces} {σ : FirstEmb K}

theorem no_quartic (hc : CenteredAtZero A.valuation) (hq : retainedAway q)
    (hs : supports A.valuation q σ) (hf : Odd (firstInertia q))
    (ht : Six.bounded A.valuation (highCoeffs (original K σ).val))
    (pole : 1<A.valuation (origInput (original K σ).val).t) : False := by
  let : CharZero (ResidueField A) := residual_charZero hc
  let x := original K σ
  let ω := (origInput x.val).g
  obtain ⟨_,large,h,p⟩ := secondary_only hc hq hs ht pole
  have v := FiberRows.actual_inputs hc x (ω:=ω) large h p
  have n := A.valuation.ne_zero_iff.mp (zero_lt_one.trans pole).ne'
  have u := v.limits (Peak.original_ratio hs hf n)
  exact Point.impossible v.sys.equations u

theorem unbounded [IsAlgClosed K] (hc : CenteredAtZero A.valuation)
    (i : Fintype FirstPlaces) (hq : q ∈ firstOddPoles i) :
    ∃ σ : FirstEmb K, supports A.valuation q σ ∧
      let x := original K σ
      escapes A.valuation x ∧ ¬packet A.valuation x ∧ Alternatives A.valuation x.val ∧
      ¬Six.bounded A.valuation (highCoeffs x.val) := by
  obtain ⟨σ,supp,ex,no,alt,rule⟩ := odd_outside_finite_high hc i hq
  obtain ⟨h,hf⟩ := (mem_firstOddPoles i q).mp hq
  exact ⟨σ,supp,ex,no,alt,fun t => no_quartic hc h supp hf t (rule t)⟩

#print axioms no_quartic
#print axioms unbounded
end Horizontal
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
