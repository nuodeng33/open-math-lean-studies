import KSFullThetaReverse

namespace KSSeed
open KSTorus Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

theorem projectDisplacement (a : Period) : quotient (displacement a) = 0 :=
  (quotientKernel _).mpr ⟨a,rfl⟩

theorem projectAdd (a : Period) (z : Pair) : quotient (z+displacement a) = quotient z := by
  rw [map_add,projectDisplacement,add_zero]

theorem canon (x : Surface) : quotient (localZ x x) = x := projects (P.source x)

theorem analyticQuotient : ContMDiff 𝓘(ℂ,Pair) 𝓘(ℂ,P.Space) ω quotient :=
  P.expAnalytic.comp cover.symm.toContinuousLinearMap.contDiff.contMDiff

theorem canonicalLift (z : Pair) :
    ∃ a, displacement a = localZ (quotient z) (quotient z) - z :=
  (quotientKernel _).mp (by rw [map_sub,canon,sub_self])

def offset (z : Pair) := Classical.choose (canonicalLift z)

theorem offsetVal (z : Pair) : displacement (offset z) = localZ (quotient z) (quotient z)-z :=
  Classical.choose_spec (canonicalLift z)

theorem atLocal (x : Surface) : offset (localZ x x) = 0 := by
  apply displacementInjective
  rw [offsetVal,canon,sub_self]
  simp [displacement]
  rfl

theorem offsetAdd (a : Period) (z : Pair) :
    offset (z+displacement a)+a = offset z := by
  apply displacementInjective
  rw [displace,offsetVal,offsetVal,projectAdd]
  abel

theorem overlapNear (p : Pair) :
    ∀ᶠ z in 𝓝 p, quotient z ∈ (P.chart (quotient p)).source :=
  analyticQuotient.continuous.continuousAt.eventually
    ((P.chart _).open_source.eventually_mem (P.source _))

theorem chartNear (p : Pair) : ∀ᶠ z in 𝓝 p,
    localZ (quotient p) (quotient z) = z + displacement (offset p) := by
  have h : P.exp (cover.symm p) ∈ (P.chart (quotient p)).source := P.source _
  filter_upwards [cover.symm.continuous.continuousAt.eventually (P.transition h)] with z hz
  change P.chart (quotient p) (quotient z) = P.chart (quotient p) (quotient p) +
    (cover.symm z - cover.symm p) at hz
  rw [offsetVal,localZ,localZ,hz,map_add,map_sub,cover.apply_symm_apply,cover.apply_symm_apply]
  abel

theorem offsetNear (p : Pair) : ∀ᶠ z in 𝓝 p,
    shift (quotient p) (quotient z) (quotient z) + offset p = offset z := by
  filter_upwards [overlapNear p,chartNear p] with z hz k
  have d : quotient z ∈ overlap (quotient p) (quotient z) := ⟨hz,P.source _⟩
  apply displacementInjective
  rw [displace,trans d,k,offsetVal z]
  abel

theorem flipShift {i j x : Surface} (h : x ∈ overlap i j) :
    shift j i x = -shift i j x := by
  have t := composition h h.1
  rw [self h.1] at t
  exact eq_neg_of_add_eq_zero_left t

end
end KSSeed