import Lift481
import Opposite481
import ActualCover481

/-! The integral comparison on the actual pair. The full comparison uses the
base vanishing in degree 26. Exactness at the upper group does not. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section

abbrev transfer := TopPair.singularChainComplexMap coverMap coeff

theorem coverProjection_epi : Epi transfer := by
  have hp : IsCoveringMap forgetSheet := basePlane_isCoveringMap
  have hs : Function.Surjective forgetSheet := basePlane_surjective
  exact epi_relative_lifts coeff forgetSheet hp hs
    (D' := upperDrop) (D := lowerDrop) (fun _ h => h)

def toTwisted : upper25 →ₗ[ℤ] twisted25 :=
  (homologyMap (kernel.ι transfer) 25).unop.hom

theorem exact_pulled_twisted : LinearMap.range pulled25 = LinearMap.ker toTwisted := by
  have := coverProjection_epi
  exact integral_image transfer 25

theorem toTwisted_pull (x : ↥(Opposite.unop ((TopPair.ofSubset lowerDrop).singularHomology coeff 25) : ModuleCat.{0} ℤ)) : toTwisted (pulled25 x) = 0 := by
  change pulled25 x ∈ LinearMap.ker toTwisted
  rw [← exact_pulled_twisted]
  exact ⟨x, rfl⟩

def baseVanishing : Prop :=
  IsZero ((TopPair.ofSubset lowerDrop).singularHomology coeff 26)

theorem comparison_of_vanishing (hd : baseVanishing) : comparisonGoal := by
  have := coverProjection_epi
  exact integral_cokernel transfer 25 hd

theorem toTwisted_surj_of_vanishing (hd : baseVanishing) :
    Function.Surjective toTwisted := by
  have := coverProjection_epi
  exact integral_surjective transfer 25 hd

#print axioms transfer
#print axioms coverProjection_epi
#print axioms toTwisted
#print axioms exact_pulled_twisted
#print axioms toTwisted_pull
#print axioms baseVanishing
#print axioms comparison_of_vanishing
#print axioms toTwisted_surj_of_vanishing
end
end MultiplicationBudget.DropUnion.Twisted481
