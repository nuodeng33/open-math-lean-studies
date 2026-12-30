import KSFullUntieFactors

namespace KSUntie
open KSOuter KSSeed KSVeil
open scoped Matrix Manifold ContDiff
noncomputable section

open KSTag (lhs rhs)
open Atlas (Multiplier)
open KSDeck (planeMap V)
open KSTurning (pull)
open KSCarrier (Arrows)
open KSPhysical (Effective)
open KSLocal (Reflection)

theorem phaseOrigin (b : Bool) : stage b 0 0 0 = 0 := by
  have e : ∀ i, entry b 0 0 0 i=0 := by
    intro i
    simp [entry]
  simp only [stage,signedSum,e,KSVeil.phaseZero,turn,neg_zero,ite_self,Finset.sum_const_zero]

theorem one (a : Grid) (x : Space) :
    (separate false).value a x = Complex.exp (stage false 0 a x) := by
  change Complex.exp (stage false 0 a x - stage true 0 0 0) = _
  rw [phaseOrigin,sub_zero]

theorem other (a : Grid) (x : Space) :
    (separate true).value a x = Complex.exp (-stage true 0 a x) := by
  change Complex.exp (stage false 0 0 0 - stage true 0 a x) = _
  rw [phaseOrigin,zero_sub]

theorem joined (a : Net) (x : Whole) :
    (separate false).value (lhs a) (lhs x)*(separate true).value (rhs a) (rhs x) =
      multiplier.value a x := by
  rw [one,other,←Complex.exp_add,←sub_eq_add_neg]
  rfl

end
end KSUntie