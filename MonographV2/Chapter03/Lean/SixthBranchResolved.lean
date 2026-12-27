import SixthBranchCertificate
import SixthBranchValuation

/-! Interface for the first pencil over an overfield of the series
ring. The chosen valuation ring is the one used in the original center.
The only source-specific inputs are the seven finite coefficient tests.
-/
namespace MF25.ReflectionSixthPacket.Lift.Poly.Weighted.Checks
open MultiplicationBudget Chart RatJet RatJet.Sixth RatJet.Sixth.Solution
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000
variable {K E : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field E] [CharZero E] [IsAlgClosed E]
    {m : AffineB.Labels K} {b : ℕ → K} {v : K} (h : Checks m b)
    (hb : AlgebraicIndependent ℚ (b ∘ pos)) (hv : v≠0)
    {ι : K⟦X⟧ →+* E} (hi : Function.Injective ι)
    (V : ValuationSubring E) (integral : ∀ z, V.valuation (ι z) ≤ 1)
    (tiny : V.valuation (ι PowerSeries.X)<1)
    (y : AffineB.Labels E)

include integral tiny hi
theorem physical (label : m 30=b 10)
    (images : (ι.comp PowerSeries.C) ∘ m=Source.ratios y ((pair h hb hv).packet.direction ι)) :
    Nonempty ((pair h hb hv).packet.Points ι V.valuation y ≃
      SeriesSolutions (pair h hb hv).packet.T) := by
  let _ : Algebra ℚ V := ((constants V ι integral).comp (algebraMap ℚ K)).toAlgebra
  let _ : CharZero (Closure V) := residue_characteristic V ι integral
  have p : Pair.Place ι V.valuation V.subtype (residueMap V) (constants V ι integral) :=
    ⟨from_ring V,constants_commute V ι integral,
      Branches.positivePlace_of_integral ι V.valuation integral tiny⟩
  have t := compare h hb hv label (ι.comp PowerSeries.C)
  rw [images] at t
  exact ⟨(Equiv.ofBijective _ (t.exhaustion hi p (faces h hb hv label _))).symm⟩

theorem count (label : m 30=b 10)
    (images : (ι.comp PowerSeries.C) ∘ m=Source.ratios y ((pair h hb hv).packet.direction ι))
    (F : Polynomial E) (hf : F.coeff 32≠0) (hy : AlgebraicIndependent ℚ y)
    (he : NormalB.normalized F=NormalB.target y)
    (h29 : y 29=ι (PowerSeries.X^15)*ι (PowerSeries.C v)) :
    Nat.card ((pair h hb hv).packet.Points ι V.valuation y)=36 ∧
      Nat.card (OrderedCenter V.valuation (y 29) F hf y hy he)=12 := by
  let _ : Algebra ℚ V := ((constants V ι integral).comp (algebraMap ℚ K)).toAlgebra
  let _ : CharZero (Closure V) := residue_characteristic V ι integral
  have p : Pair.Place ι V.valuation V.subtype (residueMap V) (constants V ι integral) :=
    ⟨from_ring V,constants_commute V ι integral,
      Branches.positivePlace_of_integral ι V.valuation integral tiny⟩
  exact ordered h hb hv label hi p images F hf hy he h29

#print axioms physical
#print axioms count
end
end MF25.ReflectionSixthPacket.Lift.Poly.Weighted.Checks
