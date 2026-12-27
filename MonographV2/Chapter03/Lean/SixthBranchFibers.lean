import SixthBranchComplete

/-! Pointwise forward and converse for the original center. Only the
eleven vanishing coordinates are substituted as power series. The
remaining constant is recovered using the actual sixth remainder. -/
namespace MF25.ReflectionSixthPacket.Chart.Branches
open MultiplicationBudget PowerSeries Lift
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000
variable {K E Γ : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field E] [CharZero E] [LinearOrderedCommGroupWithZero Γ]
    (d : Branches K) (ι : K⟦X⟧ →+* E) (ν : Valuation E Γ) (y : AffineB.Labels E)

def readPoint (s : SeriesSolutions d.T) : E × Normal E :=
  let p := d.evaluate ι s
  (p.1,recovered (NormalB.target y) (d.direction ι) p.1 p.2)

def AllBranches :=
  (∀ s : SeriesSolutions d.T,
    let p := d.readPoint ι y s
    physical (NormalB.target y) (center ν) (d.direction ι) p.1 p.2) ∧
  (∀ Z a, Z≠0 → a.e≠0 → a.w≠0 → Rel (d.direction ι) Z a →
    center ν Z a → Genuine (NormalB.target y) (recover (d.direction ι) Z a) →
      ∃! s : SeriesSolutions d.T, d.readPoint ι y s=(Z,a))

theorem all_of_decoded (hi : Function.Injective ι) (tiny : PositivePlace ι ν)
    (base : d.CenteredSeries) (hr : d.ReadsRows ι y)
    (bij : Function.Bijective (d.decodedPoint ι ν y hi tiny base hr)) :
    d.AllBranches ι ν y := by
  let f := d.decodedPoint ι ν y hi tiny base hr
  refine ⟨fun s => (f s).property.2.2.2.2,?_⟩
  intro Z a hZ he hw rel sm eq
  let p : d.Points ι ν y := ⟨(Z,a),hZ,he,hw,rel,hZ,he,hw,rel,sm,eq⟩
  obtain ⟨s,h⟩ := bij.2 p
  refine ⟨s,congrArg Subtype.val h,?_⟩
  intro t ht
  apply bij.1
  rw [h]
  exact Subtype.ext ht

#print axioms all_of_decoded
end
end MF25.ReflectionSixthPacket.Chart.Branches

namespace MF25.ReflectionSixthPacket.Labels
open MultiplicationBudget Chart Lift Lift.Poly Lift.Poly.Weighted
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 32000

variable {K E : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Field E] [CharZero E] [IsAlgClosed E]

def originalPair (v : NormalB.Labels K) (hv : AlgebraicIndependent ℚ v) : Pair K :=
  (initial_ratios v (hv.ne_zero 29)).checks.pair (independent hv) (hv.ne_zero 29)

theorem four_branches (ι : K⟦X⟧ →+* E) (v : NormalB.Labels K)
    (hi : Function.Injective ι) (hv : AlgebraicIndependent ℚ v)
    (V : ValuationSubring E) (integral : ∀ z, V.valuation (ι z)≤1)
    (tiny : V.valuation (ι PowerSeries.X)<1) :
    (originalPair v hv).packet.AllBranches ι V.valuation (pencil ι v) := by
  let _ : Algebra ℚ V := ((constants V ι integral).comp (algebraMap ℚ K)).toAlgebra
  let _ : CharZero (Closure V) := residue_characteristic V ι integral
  have p : Pair.Place ι V.valuation V.subtype (residueMap V) (constants V ι integral) :=
    ⟨from_ring V,constants_commute V ι integral,
      Branches.positivePlace_of_integral ι V.valuation integral tiny⟩
  have jets := (initial_ratios v (hv.ne_zero 29)).checks
  have t := jets.compare (independent hv) (hv.ne_zero 29) rfl (ι.comp PowerSeries.C)
  have e : pencil ι v 29=(originalPair v hv).packet.direction ι := direction ι v
  rw [units ι v hi,e] at t
  exact Branches.all_of_decoded _ _ _ _ hi p.small _ _
    (t.exhaustion hi p (jets.faces (independent hv) (hv.ne_zero 29) rfl _))

#print axioms four_branches
end
end MF25.ReflectionSixthPacket.Labels
